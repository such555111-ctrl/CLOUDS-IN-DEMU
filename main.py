import os
import json
import uuid
import logging
import threading
import functools
import re
import io
import math
import time
import hmac
import hashlib
import gzip
from collections import OrderedDict
from urllib.parse import parse_qsl
from datetime import datetime, timedelta, timezone

from flask import Flask, request, send_from_directory, abort, jsonify, Response
import telebot
from telebot import types

import pvz                                   # пункты выдачи СДЭК и 5Post (карта в оформлении заказа)

from sqlalchemy import (create_engine, Column, Integer, BigInteger, String, Text,
                        Boolean, DateTime, CheckConstraint, UniqueConstraint, LargeBinary, Float, JSON, func)
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.exc import IntegrityError
from sqlalchemy.orm import declarative_base, sessionmaker, scoped_session

logging.basicConfig(level=logging.INFO)
log = logging.getLogger("clouds_in_demu")

BOT_TOKEN = os.environ.get("BOT_TOKEN")
if not BOT_TOKEN:
    raise RuntimeError("Переменная окружения BOT_TOKEN не задана")

# Render автоматически прокидывает RENDER_EXTERNAL_URL для web-сервисов.
# Можно переопределить вручную через WEBHOOK_URL, если нужно.
BASE_URL = (os.environ.get("WEBHOOK_URL") or os.environ.get("RENDER_EXTERNAL_URL") or "").rstrip("/")

# Telegram-аккаунт менеджера (без @) — на него ведёт кнопка «Написать менеджеру».
SHOP_CONTACT = (os.environ.get("SHOP_CONTACT") or "").lstrip("@").strip()

# Ссылки на канал с ассортиментом/новостями и на канал с отзывами (можно переопределить переменными окружения).
CHANNEL_URL = (os.environ.get("CHANNEL_URL") or "").strip()
REVIEWS_URL = (os.environ.get("REVIEWS_URL") or "").strip()

# Пароль для входа в админ-панель (/admin). Задаётся в переменных окружения.
ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD")

# Telegram ID администратора(ов). Только этим пользователям бот присылает
# ссылку на админ-панель по команде /start. Можно указать несколько ID
# через запятую: "111111,222222".
ADMIN_CHAT_IDS = {
    int(x.strip())
    for x in os.environ.get("ADMIN_CHAT_ID", "").split(",")
    if x.strip().lstrip("-").isdigit()
}

APP_DIR = os.path.dirname(os.path.abspath(__file__))
PRODUCTS_FILE = os.path.join(APP_DIR, "products.json")
ORDERS_FILE = os.path.join(APP_DIR, "orders.json")
QUESTIONS_FILE = os.path.join(APP_DIR, "questions.json")
PROMOS_FILE = os.path.join(APP_DIR, "promos.json")
UPLOAD_DIR = os.path.join(APP_DIR, "uploads")   # только для разового переноса старых фото в базу

# Доставка и самовывоз
try:
    DELIVERY_FEE = int(os.environ.get("DELIVERY_FEE", "59"))
except ValueError:
    DELIVERY_FEE = 59
# Бесплатная доставка от этой суммы товаров (после промокода, до списания баллов). 0 — отключить.
try:
    FREE_DELIVERY_FROM = int(os.environ.get("FREE_DELIVERY_FROM", "990"))
except ValueError:
    FREE_DELIVERY_FROM = 990


# Способы оплаты доставки: настраиваются для каждого района
PAYMENT_LABELS = {"prepay": "Перевод по реквизитам", "courier": "Наличными при встрече"}
PAYMENT_MODES = ("prepay", "courier", "both")


def district_payment(d):
    """Условие оплаты района: prepay | courier | both (у старых районов без настройки — both)."""
    v = d.get("payment")
    return v if v in PAYMENT_MODES else "both"


def allowed_payments(d):
    mode = district_payment(d)
    return ["prepay", "courier"] if mode == "both" else [mode]


def delivery_fee_for(goods_total, base_fee=None):
    """Стоимость доставки: 0 ₽ от FREE_DELIVERY_FROM, иначе цена района (base_fee) или DELIVERY_FEE,
    если районы не настроены."""
    if FREE_DELIVERY_FROM > 0 and goods_total >= FREE_DELIVERY_FROM:
        return 0
    return DELIVERY_FEE if base_fee is None else base_fee


PICKUP_POINTS = [
    p.strip() for p in (os.environ.get("PICKUP_POINTS") or "ВМЗ (самовывоз)").split(",") if p.strip()
]

PVZ_OWN = "own"                                  # «свои» пункты выдачи из админки (без API-ключей)
PVZ_OWN_NAME = "Наши пункты"

# Доставка в пункт выдачи СДЭК / 5Post (выбор на карте). Фиксированная наценка за доставку в рублях;
# 0 — не добавляем к заказу (клиент платит перевозчику по тарифу при получении).
try:
    PVZ_FEE = max(0, int(os.environ.get("PVZ_FEE", "0")))
except ValueError:
    PVZ_FEE = 0

# ---------------------------------------------------------------------
#  Оплата: перевод по реквизитам (с ручным подтверждением) и наличные при встрече
# ---------------------------------------------------------------------
# Реквизиты можно поменять переменными окружения без правки кода. Пустое значение скрывает строку.
PAY_PHONE = (os.environ.get("PAY_PHONE", "+79505449249") or "").strip()
PAY_BANK = (os.environ.get("PAY_BANK", "Россельхозбанк") or "").strip()
PAY_ALT = (os.environ.get("PAY_ALT", "МТС Деньги") or "").strip()
PAY_MANAGER = (os.environ.get("PAY_MANAGER", "@CLOUDS_IN_0") or "").strip()
if PAY_MANAGER and not PAY_MANAGER.startswith("@"):
    PAY_MANAGER = "@" + PAY_MANAGER

PAY_TRANSFER, PAY_CASH = "transfer", "cash"
PAY_METHOD_LABELS = {PAY_TRANSFER: "Перевод по реквизитам", PAY_CASH: "Наличными при встрече"}
# статус оплаты: сохраняется в заказе вместе со временем изменения (order["payment"])
PAY_STATUS_LABELS = {
    "awaiting_receipt": "Ожидает чек",
    "pending": "Чек получен, ожидает проверки",
    "confirmed": "Оплата подтверждена",
    "not_confirmed": "Оплата не подтверждена",
    "cash": "Наличными при встрече",
}
# старые настройки района («Предоплата» / «Оплата курьеру») соответствуют новым способам оплаты
DISTRICT_PAY_TO_METHOD = {"prepay": PAY_TRANSFER, "courier": PAY_CASH}
METHOD_TO_DISTRICT_PAY = {v: k for k, v in DISTRICT_PAY_TO_METHOD.items()}

RECEIPT_MAX_BYTES = 7 * 1024 * 1024        # чек: фото или PDF до 7 МБ

# Программа лояльности: 1 балл = 1 рубль
def _env_float(name, default):
    try:
        return float(os.environ.get(name, default))
    except ValueError:
        return float(default)

POINT_VALUE = _env_float("POINT_VALUE_RUB", 0.5)             # 1 балл = 0,5 ₽
CASHBACK_PERCENT = _env_float("CASHBACK_PERCENT", 5)        # % кешбэка от суммы, оплаченной рублями
MAX_POINTS_PERCENT = _env_float("MAX_POINTS_PERCENT", 30)   # макс. доля суммы заказа, которую можно оплатить баллами

ALLOWED_IMAGE_EXT = {".jpg", ".jpeg", ".png", ".webp", ".gif"}
ALLOWED_BADGES = {"hit", "trend", "sale", "instock"}
ALLOWED_PROMO_TYPES = {"percent", "fixed"}

bot = telebot.TeleBot(BOT_TOKEN, threaded=False)
app = Flask(__name__)


@app.after_request
def _gzip_text(resp):
    """Сжимает JSON/текст (каталог, заказы, списки в админке) — на мобильном интернете это в разы быстрее."""
    try:
        if (resp.status_code == 200 and not resp.direct_passthrough
                and resp.mimetype in ("application/json", "text/plain")
                and "Content-Encoding" not in resp.headers
                and "gzip" in request.headers.get("Accept-Encoding", "")):
            data = resp.get_data()
            if len(data) >= 1024:
                resp.set_data(gzip.compress(data, 5))
                resp.headers["Content-Encoding"] = "gzip"
                resp.headers["Vary"] = "Accept-Encoding"
    except Exception:
        pass
    return resp


_HTML_CACHE = {}


def serve_html(name):
    """Отдаёт index.html / admin.html: файл читается и сжимается один раз, дальше — 304 по ETag."""
    path = os.path.join(APP_DIR, name)
    mtime = os.path.getmtime(path)
    ent = _HTML_CACHE.get(name)
    if not ent or ent["mtime"] != mtime:
        with open(path, "rb") as fh:
            raw = fh.read()
        ent = {"mtime": mtime, "raw": raw, "gz": gzip.compress(raw, 6),
               "etag": hashlib.md5(raw).hexdigest()}
        _HTML_CACHE[name] = ent
    use_gz = "gzip" in request.headers.get("Accept-Encoding", "")
    resp = Response(ent["gz"] if use_gz else ent["raw"], mimetype="text/html")
    if use_gz:
        resp.headers["Content-Encoding"] = "gzip"
    resp.headers["Vary"] = "Accept-Encoding"
    resp.headers["Cache-Control"] = "no-cache"
    resp.set_etag(ent["etag"] + ("-gz" if use_gz else ""))
    return resp.make_conditional(request)
app.config["MAX_CONTENT_LENGTH"] = 8 * 1024 * 1024  # 8 МБ на файл


# =====================================================================
#  ОТЗЫВЫ: база данных, API и модерация в Telegram
# =====================================================================

DATABASE_URL = os.environ.get("DATABASE_URL") or "sqlite:///" + os.path.join(APP_DIR, "shop.db")
if DATABASE_URL.startswith("postgres://"):          # старый формат ссылки
    DATABASE_URL = DATABASE_URL.replace("postgres://", "postgresql://", 1)

engine = create_engine(
    DATABASE_URL, pool_pre_ping=True, pool_recycle=300,
    json_serializer=lambda o: json.dumps(o, ensure_ascii=False),
)
SessionLocal = scoped_session(sessionmaker(bind=engine, expire_on_commit=False))
Base = declarative_base()


class Review(Base):
    __tablename__ = "reviews"
    __table_args__ = (CheckConstraint("rating BETWEEN 1 AND 5", name="ck_reviews_rating"),)

    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    author_name = Column(String(64), nullable=False)
    rating      = Column(Integer, nullable=False)
    text        = Column(Text, nullable=False)
    is_approved = Column(Boolean, nullable=False, default=False, index=True)
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc), index=True)

    def to_public(self):
        """Публичный вид: telegram_id наружу не отдаём."""
        created = self.created_at
        if created is not None and created.tzinfo is None:     # SQLite отдаёт без tz
            created = created.replace(tzinfo=timezone.utc)
        return {
            "id": self.id,
            "author_name": self.author_name,
            "rating": self.rating,
            "text": self.text,
            "created_at": created.isoformat() if created else None,
        }

    def to_admin(self):
        """Вид для админ-панели: с ID автора и статусом модерации."""
        d = self.to_public()
        d["telegram_id"] = self.telegram_id
        d["is_approved"] = bool(self.is_approved)
        return d


# ---------------------------------------------------------------------
#  ВСЕ ДАННЫЕ МАГАЗИНА — В БАЗЕ (Neon): товары, заказы, вопросы, промокоды, фото
# ---------------------------------------------------------------------
EXT_MIME = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png",
            ".webp": "image/webp", ".gif": "image/gif"}
JSONType = JSON().with_variant(JSONB(), "postgresql")


class _DocMixin:
    """Документ с числовым id и JSON-телом — та же структура, что раньше лежала в *.json."""
    id   = Column(Integer, primary_key=True, autoincrement=False)
    data = Column(JSONType, nullable=False)


class Product(_DocMixin, Base):
    __tablename__ = "products"


class Order(_DocMixin, Base):
    __tablename__ = "orders"


class Question(_DocMixin, Base):
    __tablename__ = "questions"


class District(_DocMixin, Base):
    """Районы доставки и их цена. Хранятся в базе (таблица districts), создаётся автоматически."""
    __tablename__ = "districts"


class PickupPoint(_DocMixin, Base):
    """Свои пункты выдачи (добавляются в админке, показываются на карте при оформлении). Таблица pickup_points создаётся автоматически."""
    __tablename__ = "pickup_points"


class Promo(_DocMixin, Base):
    __tablename__ = "promos"


class Announcement(_DocMixin, Base):
    """Акции и объявления для покупателей. Таблица announcements создаётся автоматически."""
    __tablename__ = "announcements"


class CatalogSection(_DocMixin, Base):
    """Боковое меню «Каталог товаров»: раздел → категории → бренды. Управляется в админке.
    Таблица catalog_sections создаётся автоматически."""
    __tablename__ = "catalog_sections"


class StoredImage(Base):
    """Фото товаров хранятся прямо в базе (bytea) и отдаются по /uploads/<имя>."""
    __tablename__ = "images"
    filename     = Column(String(80), primary_key=True)
    content_type = Column(String(64), nullable=False)
    data         = Column(LargeBinary, nullable=False)
    created_at   = Column(DateTime(timezone=True), nullable=False,
                          default=lambda: datetime.now(timezone.utc))


class Meta(Base):
    __tablename__ = "meta"
    key   = Column(String(64), primary_key=True)
    value = Column(Text)


class LoyaltyUser(Base):
    """Баланс баллов покупателя. 1 балл = 1 рубль."""
    __tablename__ = "loyalty_users"
    id             = Column(Integer, primary_key=True)
    telegram_id    = Column(BigInteger, nullable=False, unique=True, index=True)
    points_balance = Column(Integer, nullable=False, default=0)
    total_spent    = Column(Float, nullable=False, default=0)
    created_at     = Column(DateTime(timezone=True), nullable=False,
                            default=lambda: datetime.now(timezone.utc))


class LoyaltyLog(Base):
    """Журнал движения баллов: заказы (авто) и ручные корректировки из админки."""
    __tablename__ = "loyalty_log"
    id            = Column(Integer, primary_key=True)
    telegram_id   = Column(BigInteger, nullable=False, index=True)
    delta         = Column(Integer, nullable=False)           # + начислено / − списано
    balance_after = Column(Integer, nullable=False)
    kind          = Column(String(16), nullable=False, default="order")   # order | admin
    note          = Column(String(255))
    created_at    = Column(DateTime(timezone=True), nullable=False,
                           default=lambda: datetime.now(timezone.utc))


class ProductRating(Base):
    """Оценка товара (1–5 звёзд). Одна оценка на пару «товар + Telegram ID» — это гарантирует
    уникальное ограничение в базе, поэтому накрутка повторными оценками невозможна.
    Таблица product_ratings создаётся автоматически при запуске."""
    __tablename__ = "product_ratings"
    __table_args__ = (
        UniqueConstraint("product_id", "telegram_id", name="uq_product_ratings_product_user"),
        CheckConstraint("rating BETWEEN 1 AND 5", name="ck_product_ratings_rating"),
    )
    id          = Column(Integer, primary_key=True)
    product_id  = Column(Integer, nullable=False, index=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    author_name = Column(String(64), nullable=False, default="")
    username    = Column(String(64))
    rating      = Column(Integer, nullable=False)
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))
    updated_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


class PaymentReceipt(Base):
    """Чек об оплате переводом (фото или PDF) хранится прямо в базе (bytea).
    Наружу публично не отдаётся: смотреть чек можно только в админ-панели и в сообщении админу в Telegram.
    Таблица payment_receipts создаётся автоматически при запуске."""
    __tablename__ = "payment_receipts"
    id           = Column(Integer, primary_key=True)
    order_id     = Column(Integer, nullable=False, index=True)
    filename     = Column(String(120), nullable=False)
    content_type = Column(String(64), nullable=False)
    size         = Column(Integer, nullable=False, default=0)
    data         = Column(LargeBinary, nullable=False)
    uploaded_by  = Column(BigInteger)                     # Telegram ID отправителя (если известен)
    created_at   = Column(DateTime(timezone=True), nullable=False,
                          default=lambda: datetime.now(timezone.utc))


class BotUser(Base):
    """Все, кто хоть раз запускал бота (получатели рассылок).
    is_blocked ставится, когда Telegram сообщает, что человек заблокировал бота."""
    __tablename__ = "bot_users"
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, unique=True, index=True)
    username    = Column(String(64))
    first_name  = Column(String(64))
    is_blocked  = Column(Boolean, nullable=False, default=False, index=True)
    first_seen  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))
    last_seen   = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


class Broadcast(Base):
    """Массовая рассылка из админки: содержимое, настройки кнопки и ход отправки."""
    __tablename__ = "broadcasts"
    id           = Column(Integer, primary_key=True)
    text         = Column(Text, nullable=False, default="")
    image        = Column(String(500))
    button_mode  = Column(String(16), nullable=False, default="catalog")   # catalog | link | none
    button_text  = Column(String(64))
    button_url   = Column(String(500))
    status       = Column(String(16), nullable=False, default="running", index=True)  # running | done | cancelled | interrupted
    total        = Column(Integer, nullable=False, default=0)
    sent         = Column(Integer, nullable=False, default=0)
    failed       = Column(Integer, nullable=False, default=0)
    blocked      = Column(Integer, nullable=False, default=0)
    created_at   = Column(DateTime(timezone=True), nullable=False,
                          default=lambda: datetime.now(timezone.utc), index=True)
    finished_at  = Column(DateTime(timezone=True))


class AbandonedCart(Base):
    """Снимок корзины покупателя (из мини-приложения). Нужен, чтобы напомнить о брошенной корзине.
    Строка удаляется, когда корзина опустела или заказ оформлен."""
    __tablename__ = "abandoned_carts"
    id               = Column(Integer, primary_key=True)
    telegram_id      = Column(BigInteger, nullable=False, unique=True, index=True)
    items            = Column(JSONType, nullable=False)       # [{id, size, qty}]
    updated_at       = Column(DateTime(timezone=True), nullable=False,
                              default=lambda: datetime.now(timezone.utc), index=True)
    reminded         = Column(Boolean, nullable=False, default=False, index=True)
    last_reminded_at = Column(DateTime(timezone=True))


class StockSubscription(Base):
    """Подписка «Сообщить о поступлении»: покупатель ждёт товар (или конкретный вкус).
    size = "" для товаров без вкусов. Строка удаляется после отправки уведомления."""
    __tablename__ = "stock_subscriptions"
    __table_args__ = (UniqueConstraint("telegram_id", "product_id", "size", name="uq_stock_sub"),)
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    product_id  = Column(Integer, nullable=False, index=True)
    size        = Column(String(64), nullable=False, default="")
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


class BlockedUser(Base):
    """Чёрный список (анти-скам): заблокированным мини-апп не открывается, бот молчит."""
    __tablename__ = "blocked_users"
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, unique=True, index=True)
    username    = Column(String(64))
    first_name  = Column(String(64))
    reason      = Column(String(200))
    blocked_by  = Column(String(32))            # admin / telegram
    blocked_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


# Отдельная фабрика сессий для данных магазина (не мешает сессиям отзывов).
DocSession = sessionmaker(bind=engine, expire_on_commit=False)

try:
    Base.metadata.create_all(engine)       # создаст все таблицы, если их ещё нет
except Exception:
    log.exception("Не удалось подключиться к базе — проверьте DATABASE_URL")


def _get_or_create_loyalty(db, tg_id, lock=False):
    q = db.query(LoyaltyUser).filter(LoyaltyUser.telegram_id == tg_id)
    if lock:
        q = q.with_for_update()          # блокировка строки в PostgreSQL (в SQLite игнорируется)
    user = q.first()
    if user is None:
        user = LoyaltyUser(telegram_id=tg_id, points_balance=0, total_spent=0)
        db.add(user)
        try:
            db.flush()
        except IntegrityError:           # параллельный запрос успел создать запись
            db.rollback()
            user = q.first()
    return user


def loyalty_get(tg_id):
    """Баланс покупателя; если записи нет — создаёт с нулевым балансом."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id)
            db.commit()
            return {"telegram_id": user.telegram_id, "points_balance": user.points_balance}
        except Exception:
            db.rollback()
            raise


def _log_loyalty(db, tg_id, delta, balance_after, kind, note):
    if delta:
        db.add(LoyaltyLog(telegram_id=tg_id, delta=int(delta), balance_after=int(balance_after),
                          kind=kind, note=(note or "")[:255]))


def loyalty_apply(tg_id, spend, earn, paid, note=""):
    """Списывает spend баллов, начисляет earn баллов, добавляет paid к total_spent — одной транзакцией.
    Бросает ValueError, если на балансе не хватает баллов. Возвращает новый баланс."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id, lock=True)
            if spend > user.points_balance:
                raise ValueError("not enough points")
            after_spend = user.points_balance - spend
            user.points_balance = after_spend + earn
            user.total_spent = float(user.total_spent or 0) + paid
            _log_loyalty(db, tg_id, -spend, after_spend, "order", note)
            _log_loyalty(db, tg_id, earn, user.points_balance, "order", note)
            db.commit()
            return user.points_balance
        except Exception:
            db.rollback()
            raise


def loyalty_revert(tg_id, spend, earn, paid, note=""):
    """Обратная операция при отмене заказа: возвращает списанные баллы, забирает начисленный кешбэк."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id, lock=True)
            old = user.points_balance
            user.points_balance = max(0, old + spend - earn)
            user.total_spent = max(0.0, float(user.total_spent or 0) - paid)
            _log_loyalty(db, tg_id, user.points_balance - old, user.points_balance, "order", note)
            db.commit()
            return user.points_balance
        except Exception:
            db.rollback()
            raise


MAX_ADMIN_POINTS = 1_000_000


def loyalty_admin_adjust(tg_id, action, amount, note):
    """Ручная корректировка баланса из админки. action: add | subtract | set | reset.
    Баланс не уходит ниже нуля. Возвращает (старый_баланс, новый_баланс)."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id, lock=True)
            old = user.points_balance
            if action == "add":
                new = old + amount
            elif action == "subtract":
                new = max(0, old - amount)
            elif action == "set":
                new = amount
            else:  # reset
                new = 0
            user.points_balance = new
            _log_loyalty(db, tg_id, new - old, new, "admin", note)
            db.commit()
            return old, new
        except Exception:
            db.rollback()
            raise


def _load_docs(model):
    with DocSession() as db:
        rows = db.query(model).order_by(model.id).all()
        return [dict(r.data) for r in rows]


def _save_docs(model, items):
    """Синхронизирует таблицу со списком items: новые добавляет, изменённые обновляет,
    пропавшие удаляет. Неизменённые строки не трогаются."""
    new = {int(it["id"]): it for it in items}
    with DocSession() as db:
        try:
            existing = {r.id: r for r in db.query(model).all()}
            for rid, row in existing.items():
                if rid not in new:
                    db.delete(row)
            for rid, it in new.items():
                row = existing.get(rid)
                if row is None:
                    db.add(model(id=rid, data=it))
                elif row.data != it:
                    row.data = it
            db.commit()
        except Exception:
            db.rollback()
            raise


try:
    from PIL import Image, ImageOps
except Exception:          # Pillow не установлен — фото сохраним как есть
    Image = None


def prepare_image(raw, ext):
    """Сжимает фото (до 1600 px, WebP), чтобы база не пухла. Возвращает (bytes, content_type, ext)."""
    fallback_type = EXT_MIME.get(ext, "application/octet-stream")
    if Image is None:
        return raw, fallback_type, ext
    try:
        img = Image.open(io.BytesIO(raw))
        if getattr(img, "n_frames", 1) > 1:          # анимированный gif/webp — не трогаем
            return raw, fallback_type, ext
        img = ImageOps.exif_transpose(img)
        img.thumbnail((1600, 1600))
        if img.mode not in ("RGB", "RGBA"):
            img = img.convert("RGBA" if "transparency" in img.info or img.mode in ("P", "LA") else "RGB")
        buf = io.BytesIO()
        img.save(buf, "WEBP", quality=85, method=4)
        return buf.getvalue(), "image/webp", ".webp"
    except Exception:
        abort(400, description="Не удалось прочитать изображение")


def purge_unused_images(candidate_urls):
    """Удаляет из базы фото, на которые больше не ссылается ни один товар."""
    names = {u.rsplit("/", 1)[-1] for u in candidate_urls if isinstance(u, str) and u.startswith("/uploads/")}
    if not names:
        return
    still_used = set()
    for p in _load_docs(Product):
        for u in (p.get("images") or []) + [p.get("image")]:
            if isinstance(u, str):
                still_used.add(u.rsplit("/", 1)[-1])
    for a in _load_docs(Announcement):                  # фото акций и объявлений тоже не трогаем
        u = a.get("image")
        if isinstance(u, str):
            still_used.add(u.rsplit("/", 1)[-1])
    try:
        with DocSession() as _db:                       # и фото рассылок (показываются в истории)
            for (u,) in _db.query(Broadcast.image).filter(Broadcast.image.isnot(None)).all():
                if isinstance(u, str):
                    still_used.add(u.rsplit("/", 1)[-1])
    except Exception:
        log.exception("Не удалось проверить фото рассылок")
    unused = names - still_used
    if not unused:
        return
    with DocSession() as db:
        try:
            db.query(StoredImage).filter(StoredImage.filename.in_(unused)).delete(synchronize_session=False)
            db.commit()
        except Exception:
            db.rollback()
            log.exception("Не удалось удалить неиспользуемые фото")


def seed_from_files_once():
    """Разовый перенос: если в базе ещё пусто, берём products/orders/questions/promos из *.json
    и фото из папки uploads/. Повторно не запускается (флаг в таблице meta)."""
    try:
        with DocSession() as db:
            if db.get(Meta, "seeded_v1"):
                return
        for model, path in ((Product, PRODUCTS_FILE), (Order, ORDERS_FILE),
                            (Question, QUESTIONS_FILE), (Promo, PROMOS_FILE)):
            if os.path.exists(path) and not _load_docs(model):
                with open(path, "r", encoding="utf-8") as f:
                    items = json.load(f)
                if items:
                    _save_docs(model, items)
                    log.info("Перенесено в базу: %s (%d)", model.__tablename__, len(items))
        if os.path.isdir(UPLOAD_DIR):
            with DocSession() as db:
                for fn in os.listdir(UPLOAD_DIR):
                    ext = os.path.splitext(fn)[1].lower()
                    if ext in ALLOWED_IMAGE_EXT and not db.get(StoredImage, fn):
                        with open(os.path.join(UPLOAD_DIR, fn), "rb") as f:
                            db.add(StoredImage(filename=fn, data=f.read(),
                                               content_type=EXT_MIME.get(ext, "application/octet-stream")))
                db.commit()
        with DocSession() as db:
            db.add(Meta(key="seeded_v1", value=datetime.now(timezone.utc).isoformat()))
            db.commit()
    except Exception:
        log.exception("Не удалось выполнить первичный перенос данных в базу")


@app.teardown_appcontext
def _close_db_session(exc=None):
    SessionLocal.remove()


REVIEW_MAX_TEXT = 2000
REVIEW_MAX_NAME = 64
REVIEW_MAX_PENDING = 3      # максимум неодобренных отзывов от одного пользователя


def review_keyboard(review_id):
    kb = types.InlineKeyboardMarkup()
    kb.row(
        types.InlineKeyboardButton("✅ Одобрить", callback_data=f"rv:ok:{review_id}"),
        types.InlineKeyboardButton("❌ Отклонить", callback_data=f"rv:no:{review_id}"),
    )
    return kb


def notify_admins_new_review(review_id, author_name, username, telegram_id, rating, text):
    who = f"{author_name} (@{username})" if username else f"{author_name} (ID {telegram_id})"
    shown = text if len(text) <= 3000 else text[:3000] + "…"
    admin_text = (
        "💬 Новый отзыв на модерацию!\n"
        f"Автор: {who}\n"
        f"Оценка: {'⭐' * rating} ({rating}/5)\n"
        f"Текст: \"{shown}\""
    )
    kb = review_keyboard(review_id)
    for admin_id in ADMIN_CHAT_IDS:
        try:
            bot.send_message(admin_id, admin_text, reply_markup=kb)
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)


# --- API отзывов ------------------------------------------------------

@app.route("/api/reviews", methods=["GET"])
def get_reviews():
    db = SessionLocal()
    try:
        items = (
            db.query(Review)
            .filter(Review.is_approved.is_(True))
            .order_by(Review.created_at.desc(), Review.id.desc())
            .all()
        )
        count = len(items)
        average = round(sum(r.rating for r in items) / count, 1) if count else 0
        return jsonify({
            "reviews": [r.to_public() for r in items],
            "average": average,       # напр. 4.8 (из 5)
            "count": count,
        })
    except Exception:
        log.exception("Не удалось загрузить отзывы")
        return jsonify({"error": "Не удалось загрузить отзывы"}), 500


@app.route("/api/reviews", methods=["POST"])
def create_review():
    data = request.get_json(force=True, silent=True) or {}

    try:
        telegram_id = int(data.get("telegram_id"))
        if telegram_id <= 0:
            raise ValueError
    except (TypeError, ValueError):
        abort(400, description="Не удалось определить Telegram-аккаунт")

    author_name = " ".join(str(data.get("author_name") or "").split())[:REVIEW_MAX_NAME]
    text = str(data.get("text") or "").strip()
    username = re.sub(r"[^A-Za-z0-9_]", "", str(data.get("username") or "").lstrip("@"))[:64]
    if not author_name:
        abort(400, description="Не указано имя автора")
    if not text:
        abort(400, description="Напишите текст отзыва")
    if len(text) > REVIEW_MAX_TEXT:
        abort(400, description=f"Отзыв слишком длинный (максимум {REVIEW_MAX_TEXT} символов)")

    raw_rating = data.get("rating")
    try:
        if isinstance(raw_rating, bool):
            raise ValueError
        rating = int(raw_rating)
    except (TypeError, ValueError):
        abort(400, description="Поставьте оценку от 1 до 5")
    if not 1 <= rating <= 5:
        abort(400, description="Оценка должна быть от 1 до 5")

    db = SessionLocal()
    try:
        pending = (
            db.query(func.count(Review.id))
            .filter(Review.telegram_id == telegram_id, Review.is_approved.is_(False))
            .scalar()
        )
        if pending >= REVIEW_MAX_PENDING:
            return jsonify({"error": "Ваши прошлые отзывы ещё на модерации — подождите немного"}), 429

        review = Review(
            telegram_id=telegram_id,
            author_name=author_name,
            rating=rating,
            text=text,
            is_approved=False,          # виден только после одобрения админом
        )
        db.add(review)
        db.commit()
        review_id = review.id
    except Exception:
        db.rollback()
        log.exception("Не удалось сохранить отзыв")
        return jsonify({"error": "Не удалось сохранить отзыв"}), 500

    notify_admins_new_review(review_id, author_name, username, telegram_id, rating, text)
    return jsonify({"ok": True, "review_id": review_id, "status": "pending"}), 201


# --- Админ-панель: все отзывы и удаление --------------------------------

@app.route("/api/admin/reviews", methods=["GET"])
def admin_get_reviews():
    require_admin()
    db = SessionLocal()
    try:
        items = db.query(Review).order_by(Review.created_at.desc(), Review.id.desc()).all()
        return jsonify([r.to_admin() for r in items])
    except Exception:
        log.exception("Не удалось загрузить отзывы для админ-панели")
        return jsonify({"error": "Не удалось загрузить отзывы"}), 500


@app.route("/api/admin/reviews/<int:rid>", methods=["DELETE"])
def admin_delete_review(rid):
    require_admin()
    db = SessionLocal()
    try:
        review = db.get(Review, rid)
        if review is None:
            abort(404, description="Отзыв не найден")
        db.delete(review)
        db.commit()
    except Exception as e:
        db.rollback()
        if getattr(e, "code", None) == 404:
            raise
        log.exception("Не удалось удалить отзыв %s", rid)
        return jsonify({"error": "Не удалось удалить отзыв"}), 500
    return "", 204


# --- Модерация кнопками в Telegram -------------------------------------

REVIEW_APPROVED_TEXT = "✅ Отзыв одобрен и опубликован в магазине"
REVIEW_REJECTED_TEXT = "❌ Отзыв отклонен"
REVIEW_DONE_TEXT = "ℹ️ Этот отзыв уже обработан"


def _finish_moderation_message(call, new_text):
    """Заменяем текст сообщения админа (кнопки при этом исчезают)."""
    try:
        bot.edit_message_text(new_text, call.message.chat.id, call.message.message_id)
    except Exception as e:
        log.warning("Не удалось обновить сообщение модерации: %s", e)


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.startswith("rv:"))
def on_review_moderation(call: types.CallbackQuery):
    # кнопки доступны только администраторам
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return

    try:
        _, action, raw_id = call.data.split(":")
        review_id = int(raw_id)
        if action not in ("ok", "no"):
            raise ValueError
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return

    db = SessionLocal()
    try:
        review = db.get(Review, review_id)

        # удалён или уже одобрен другим админом
        if review is None or review.is_approved:
            bot.answer_callback_query(call.id, "Этот отзыв уже обработан")
            _finish_moderation_message(call, REVIEW_DONE_TEXT)
            return

        if action == "ok":
            review.is_approved = True
            db.commit()
            result_text = REVIEW_APPROVED_TEXT
        else:
            db.delete(review)
            db.commit()
            result_text = REVIEW_REJECTED_TEXT
    except Exception:
        db.rollback()
        log.exception("Ошибка модерации отзыва %s", review_id)
        bot.answer_callback_query(call.id, "Ошибка базы данных, попробуйте ещё раз", show_alert=True)
        return
    finally:
        SessionLocal.remove()

    bot.answer_callback_query(call.id, "Готово")
    _finish_moderation_message(call, result_text)


# --- Вспомогательные функции для товаров и авторизации админа -----------

# Данные лежат в json-файлах, а gunicorn работает в нескольких потоках —
# блокировка не даёт двум запросам одновременно списать/перезаписать остатки.
DATA_LOCK = threading.RLock()


def locked(fn):
    @functools.wraps(fn)
    def wrapper(*args, **kwargs):
        with DATA_LOCK:
            return fn(*args, **kwargs)
    return wrapper


def require_admin():
    if not ADMIN_PASSWORD:
        abort(403, description="ADMIN_PASSWORD не задан на сервере")
    supplied = request.headers.get("X-Admin-Password", "")
    if supplied != ADMIN_PASSWORD:
        abort(401, description="Неверный пароль")


def load_products():
    return _load_docs(Product)


_PRODUCTS_CACHE = {"ts": 0.0, "body": None}


def save_products(items):
    try:
        old_items = _load_docs(Product)     # состояние до сохранения — чтобы заметить, что товар появился в наличии
    except Exception:
        old_items = None
    _save_docs(Product, items)
    _PRODUCTS_CACHE["body"] = None          # каталог изменился — сбрасываем кэш витрины
    if old_items is not None:
        try:
            queue_restock_notifications(old_items, items)
        except Exception:
            log.exception("Не удалось запустить уведомления о поступлении")


def load_orders():
    return _load_docs(Order)


def save_orders(items):
    _save_docs(Order, items)


def load_questions():
    return _load_docs(Question)


def save_questions(items):
    _save_docs(Question, items)


def load_districts():
    return _load_docs(District)


def save_districts(items):
    _save_docs(District, items)


def load_pickup_points():
    return _load_docs(PickupPoint)


def save_pickup_points(items):
    _save_docs(PickupPoint, items)


def load_promos():
    return _load_docs(Promo)


def save_promos(items):
    _save_docs(Promo, items)


def load_announcements():
    return _load_docs(Announcement)


def save_announcements(items):
    _save_docs(Announcement, items)


seed_from_files_once()


def replace_catalog_once(flag="catalog_v2"):
    """Разовая замена каталога: все прежние товары удаляются, вместо них — товары из products.json.
    Заказы, баллы и промокоды не затрагиваются. Выполняется один раз (флаг в таблице meta)."""
    try:
        with DocSession() as db:
            if db.get(Meta, flag):
                return
        with open(PRODUCTS_FILE, "r", encoding="utf-8") as f:
            items = json.load(f)
        if not items:
            return
        old_urls = [u for p in _load_docs(Product) for u in (p.get("images") or []) + [p.get("image")]]
        _save_docs(Product, items)                      # лишние (старые) удаляются, новые добавляются
        purge_unused_images(old_urls)                   # фото старых товаров тоже чистим
        with DocSession() as db:
            db.add(Meta(key=flag, value=datetime.now(timezone.utc).isoformat()))
            db.commit()
        log.info("Каталог заменён: %d товаров", len(items))
    except Exception:
        log.exception("Не удалось заменить каталог")


replace_catalog_once()


# ---------------------------------------------------------------------
#  МЕНЮ КАТАЛОГА: разделы → категории → бренды (управляется в админке, вкладка «Категории»)
#  Раздел: {id, name, sort, active, categories:[{id, name, brands:[...]}]}
#  У товара по-прежнему строки category / subcategory — они должны совпадать с названиями из меню.
# ---------------------------------------------------------------------
DEFAULT_MENU = [
    ("Всё для вейпа", ["Одноразки", "Жидкость", "Поды", "Расходники", "Ватки"]),
    ("Жевательный табак", ["Шайбы"]),
    ("Импортные сигареты / сигариллы", ["Сигареты"]),
]


def load_catalog():
    return sorted(_load_docs(CatalogSection), key=lambda s: (s.get("sort", 0), s.get("id", 0)))


def save_catalog(items):
    for i, s in enumerate(items):
        s["sort"] = i
    _save_docs(CatalogSection, items)


def seed_catalog_once(flag="catalog_menu_v1"):
    """Один раз заполняет меню текущими разделами и категориями, которые уже есть у товаров."""
    try:
        with DocSession() as db:
            if db.get(Meta, flag):
                return
        if not _load_docs(CatalogSection):
            prods = _load_docs(Product)
            brands, used = {}, []
            for p in prods:
                c = (p.get("category") or "").strip()
                b = (p.get("subcategory") or "").strip()
                if c and c not in used:
                    used.append(c)
                if c and b and b != "Другие" and b not in brands.setdefault(c, []):
                    brands[c].append(b)
            cid = [0]

            def mk(name):
                cid[0] += 1
                return {"id": cid[0], "name": name, "brands": brands.get(name, [])}

            sections, placed = [], set()
            for i, (sname, cats) in enumerate(DEFAULT_MENU):
                sections.append({"id": i + 1, "name": sname, "sort": i, "active": True,
                                 "categories": [mk(c) for c in cats]})
                placed.update(cats)
            rest = [c for c in used if c not in placed]
            if rest:
                sections.append({"id": len(sections) + 1, "name": "Другое", "sort": len(sections), "active": True,
                                 "categories": [mk(c) for c in rest]})
            _save_docs(CatalogSection, sections)
        with DocSession() as db:
            db.add(Meta(key=flag, value=datetime.now(timezone.utc).isoformat()))
            db.commit()
    except Exception:
        log.exception("Не удалось заполнить меню каталога")


seed_catalog_once()


def _clean_name(raw, limit=64):
    return " ".join(str(raw or "").split())[:limit]


def _clean_brands(raw):
    out, seen = [], set()
    for b in (raw if isinstance(raw, list) else []):
        b = _clean_name(b)
        if b and b.casefold() not in seen and b != "Другие":
            seen.add(b.casefold())
            out.append(b)
    return out[:200]


def _iter_cats(sections):
    for s in sections:
        for c in s.get("categories", []):
            yield s, c


def _find_cat(sections, cid):
    for s, c in _iter_cats(sections):
        if c.get("id") == cid:
            return s, c
    return None, None


def _cat_taken(sections, name, skip_id=None):
    return any(c.get("id") != skip_id and c["name"].casefold() == name.casefold() for _, c in _iter_cats(sections))


def _count_products(cat_names):
    names = set(cat_names)
    return sum(1 for p in load_products() if (p.get("category") or "") in names)


def canonical_category(raw, current=None):
    """Категория товара должна быть из меню каталога. Возвращает название ровно как в меню.
    Если меню пустое или категория не менялась — принимается как есть."""
    cat = _clean_name(raw)
    if not cat or cat == current:
        return cat
    names = {c["name"].casefold(): c["name"] for _, c in _iter_cats(load_catalog())}
    if not names:
        return cat
    if cat.casefold() not in names:
        abort(400, description="Выберите категорию из списка (категории настраиваются во вкладке «Категории»)")
    return names[cat.casefold()]


def _new_cat_id(sections):
    return max([c.get("id", 0) for _, c in _iter_cats(sections)], default=0) + 1


def _admin_catalog(sections=None):
    sections = sections if sections is not None else load_catalog()
    counts = {}
    for p in load_products():
        counts[p.get("category") or ""] = counts.get(p.get("category") or "", 0) + 1
    out = []
    for s in sections:
        d = dict(s)
        d["categories"] = [dict(c, products=counts.get(c["name"], 0)) for c in s.get("categories", [])]
        out.append(d)
    return out


@app.route("/api/catalog", methods=["GET"])
def public_catalog():
    """Меню каталога для витрины: только включённые разделы."""
    sections = [{"id": s["id"], "name": s["name"],
                 "categories": [{"name": c["name"], "brands": c.get("brands", [])} for c in s.get("categories", [])]}
                for s in load_catalog() if s.get("active", True)]
    resp = jsonify(sections)
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.route("/api/admin/catalog", methods=["GET"])
def admin_get_catalog():
    require_admin()
    return jsonify(_admin_catalog())


@app.route("/api/admin/catalog/sections", methods=["POST"])
@locked
def admin_create_section():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    name = _clean_name(data.get("name"))
    if not name:
        abort(400, description="Укажите название раздела")
    sections = load_catalog()
    if any(s["name"].casefold() == name.casefold() for s in sections):
        abort(400, description="Раздел с таким названием уже есть")
    sections.append({"id": max([s.get("id", 0) for s in sections], default=0) + 1,
                     "name": name, "active": True, "categories": []})
    save_catalog(sections)
    return jsonify(_admin_catalog()), 201


@app.route("/api/admin/catalog/sections/<int:sid>", methods=["PUT"])
@locked
def admin_update_section(sid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    sections = load_catalog()
    for s in sections:
        if s.get("id") == sid:
            if "name" in data:
                name = _clean_name(data.get("name"))
                if not name:
                    abort(400, description="Укажите название раздела")
                if any(x["id"] != sid and x["name"].casefold() == name.casefold() for x in sections):
                    abort(400, description="Раздел с таким названием уже есть")
                s["name"] = name
            if "active" in data:
                s["active"] = bool(data.get("active"))
            save_catalog(sections)
            return jsonify(_admin_catalog())
    abort(404, description="Раздел не найден")


@app.route("/api/admin/catalog/sections/<int:sid>", methods=["DELETE"])
@locked
def admin_delete_section(sid):
    require_admin()
    sections = load_catalog()
    sec = next((s for s in sections if s.get("id") == sid), None)
    if not sec:
        abort(404, description="Раздел не найден")
    n = _count_products([c["name"] for c in sec.get("categories", [])])
    if n:
        abort(400, description=f"В категориях раздела есть товары ({n} шт.). Сначала перенесите их в другую категорию")
    save_catalog([s for s in sections if s.get("id") != sid])
    return jsonify(_admin_catalog())


@app.route("/api/admin/catalog/sections/<int:sid>/categories", methods=["POST"])
@locked
def admin_create_category(sid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    name = _clean_name(data.get("name"))
    if not name:
        abort(400, description="Укажите название категории")
    sections = load_catalog()
    sec = next((s for s in sections if s.get("id") == sid), None)
    if not sec:
        abort(404, description="Раздел не найден")
    if _cat_taken(sections, name):
        abort(400, description="Категория с таким названием уже есть")
    sec.setdefault("categories", []).append(
        {"id": _new_cat_id(sections), "name": name, "brands": _clean_brands(data.get("brands"))})
    save_catalog(sections)
    return jsonify(_admin_catalog()), 201


@app.route("/api/admin/catalog/categories/<int:cid>", methods=["PUT"])
@locked
def admin_update_category(cid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    sections = load_catalog()
    sec, cat = _find_cat(sections, cid)
    if not cat:
        abort(404, description="Категория не найдена")
    renamed = None
    if "name" in data:
        name = _clean_name(data.get("name"))
        if not name:
            abort(400, description="Укажите название категории")
        if _cat_taken(sections, name, skip_id=cid):
            abort(400, description="Категория с таким названием уже есть")
        if name != cat["name"]:
            renamed = (cat["name"], name)
            cat["name"] = name
    if "brands" in data:
        cat["brands"] = _clean_brands(data.get("brands"))
    if "section_id" in data:
        target = next((s for s in sections if s.get("id") == data.get("section_id")), None)
        if not target:
            abort(400, description="Раздел не найден")
        if target is not sec:
            sec["categories"] = [c for c in sec["categories"] if c.get("id") != cid]
            target.setdefault("categories", []).append(cat)
    save_catalog(sections)
    if renamed:                                   # переименовали категорию — товары переезжают вместе с ней
        items = load_products()
        for p in items:
            if p.get("category") == renamed[0]:
                p["category"] = renamed[1]
        save_products(items)
    return jsonify(_admin_catalog())


@app.route("/api/admin/catalog/categories/<int:cid>", methods=["DELETE"])
@locked
def admin_delete_category(cid):
    require_admin()
    sections = load_catalog()
    sec, cat = _find_cat(sections, cid)
    if not cat:
        abort(404, description="Категория не найдена")
    n = _count_products([cat["name"]])
    if n:
        abort(400, description=f"В категории есть товары ({n} шт.). Сначала перенесите их в другую категорию")
    sec["categories"] = [c for c in sec["categories"] if c.get("id") != cid]
    save_catalog(sections)
    return jsonify(_admin_catalog())


@app.route("/api/admin/catalog/categories/<int:cid>/brands", methods=["POST"])
@locked
def admin_add_brand(cid):
    """Быстро добавить бренд в категорию (кнопка «＋ Новый бренд» в форме товара)."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    brand = _clean_name(data.get("name"))
    if not brand or brand == "Другие":
        abort(400, description="Укажите название бренда")
    sections = load_catalog()
    sec, cat = _find_cat(sections, cid)
    if not cat:
        abort(404, description="Категория не найдена")
    cat["brands"] = _clean_brands((cat.get("brands") or []) + [brand])
    save_catalog(sections)
    return jsonify({"brand": next(b for b in cat["brands"] if b.casefold() == brand.casefold()),
                    "catalog": _admin_catalog()})


@app.route("/api/admin/catalog/move", methods=["POST"])
@locked
def admin_move_catalog_item():
    """Сдвинуть раздел или категорию вверх/вниз: {kind:'section'|'category', id, dir:-1|1}."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    step = -1 if data.get("dir") == -1 else 1
    try:
        iid = int(data.get("id"))
    except (TypeError, ValueError):
        abort(400, description="Некорректный id")
    sections = load_catalog()
    if data.get("kind") == "section":
        lst = sections
    else:
        sec, cat = _find_cat(sections, iid)
        if not cat:
            abort(404, description="Категория не найдена")
        lst = sec["categories"]
    i = next((k for k, x in enumerate(lst) if x.get("id") == iid), None)
    if i is None:
        abort(404, description="Элемент не найден")
    j = i + step
    if 0 <= j < len(lst):
        lst[i], lst[j] = lst[j], lst[i]
        save_catalog(sections)
    return jsonify(_admin_catalog())


def fmt_price(n):
    n = float(n)
    if n.is_integer():
        return f"{int(n):,}".replace(",", " ") + " ₽"
    return f"{n:,.2f}".replace(",", " ").replace(".", ",") + " ₽"


def sanitize_images(raw):
    if isinstance(raw, list):
        return [str(u).strip() for u in raw if isinstance(u, (str,)) and str(u).strip()]
    if isinstance(raw, str) and raw.strip():
        return [raw.strip()]
    return []


def sanitize_badge(raw):
    b = str(raw or "").strip().lower()
    return b if b in ALLOWED_BADGES else None


def sanitize_stock(raw):
    """Остаток на складе: целое >= 0 либо None (None = учёт не ведётся, товар без ограничений)."""
    if raw is None or (isinstance(raw, str) and not raw.strip()):
        return None
    try:
        v = int(float(raw))
    except (TypeError, ValueError):
        return None
    return max(0, min(v, 1_000_000))


def qty_by_product(items):
    """Суммарное количество по id товара (один товар может быть в корзине с разными вкусами)."""
    totals = {}
    for i in items:
        try:
            pid = int(i.get("id"))
            qty = int(i.get("qty") or 1)
        except (TypeError, ValueError, AttributeError):
            continue
        totals[pid] = totals.get(pid, 0) + qty
    return totals


def sanitize_variants(raw):
    """Варианты вкусов товара: [{"name": "Манго", "stock": 10 | None}].
    stock=None — для этого вкуса учёт не ведётся (без ограничений). Пустые и повторяющиеся названия отбрасываются."""
    out, seen = [], set()
    if not isinstance(raw, list):
        return out
    for v in raw[:60]:
        if isinstance(v, dict):
            name, stock = v.get("name"), v.get("stock")
        else:
            name, stock = v, None
        name = " ".join(str(name or "").split())[:60]
        if not name or name.casefold() in seen:
            continue
        seen.add(name.casefold())
        out.append({"name": name, "stock": sanitize_stock(stock)})
    return out


def sync_variant_fields(p):
    """Если у товара есть вкусы: sizes = их названия, общий stock = сумма остатков
    (None, если хотя бы у одного вкуса учёт не ведётся). Так витрина и старый код продолжают работать."""
    vs = p.get("variants") or []
    if not vs:
        return
    p["sizes"] = [v["name"] for v in vs]
    stocks = [v.get("stock") for v in vs]
    p["stock"] = None if any(x is None for x in stocks) else sum(int(x) for x in stocks)


def find_variant(p, size):
    """Вкус товара по названию (без учёта регистра и лишних пробелов). Единственный вкус подходит и при пустом size."""
    vs = p.get("variants") or []
    key = " ".join(str(size or "").split()).casefold()
    if not key and len(vs) == 1:
        return vs[0]
    for v in vs:
        if v["name"].casefold() == key:
            return v
    return None


def _lines_by_product(items):
    """{id товара: {вкус/вариант: количество}} по позициям заказа."""
    res = {}
    for i in items:
        try:
            pid = int(i.get("id"))
            qty = int(i.get("qty") or 1)
        except (TypeError, ValueError, AttributeError):
            continue
        size = str(i.get("size") or "").strip()
        res.setdefault(pid, {})
        res[pid][size] = res[pid].get(size, 0) + qty
    return res


def _variant_demand(p, sizes):
    """Сколько нужно по каждому вкусу: ({название вкуса: количество}, ошибка либо None)."""
    demand = {}
    for size, qty in sizes.items():
        v = find_variant(p, size)
        if v is None:
            if not size:
                return demand, f"«{p.get('name')}» — выберите вкус"
            return demand, f"«{p.get('name')}» — вкуса «{size}» больше нет, обновите каталог"
        demand[v["name"]] = demand.get(v["name"], 0) + qty
    return demand, None


def check_stock(items, products_list=None, by_id=None):
    """Только проверяет, хватает ли остатков (ничего не списывает). Возвращает текст ошибки либо None.
    Для товаров со вкусами остаток проверяется отдельно по каждому вкусу."""
    if by_id is None:
        by_id = {p.get("id"): p for p in (products_list or load_products())}
    for pid, sizes in _lines_by_product(items).items():
        p = by_id.get(pid)
        if not p:
            continue
        if p.get("variants"):
            demand, err = _variant_demand(p, sizes)
            if err:
                return err
            for vname, qty in demand.items():
                v = find_variant(p, vname)
                if v.get("stock") is None:
                    continue
                have = int(v["stock"])
                if have <= 0:
                    return f"«{p.get('name')}» ({vname}) — нет в наличии"
                if qty > have:
                    return f"«{p.get('name')}» ({vname}) — доступно только {have} шт."
            continue
        if p.get("stock") is None:
            continue
        qty = sum(sizes.values())
        have = int(p["stock"])
        if have <= 0:
            return f"«{p.get('name')}» — нет в наличии"
        if qty > have:
            return f"«{p.get('name')}» — доступно только {have} шт."
    return None


def reserve_stock(items):
    """Проверяет остатки и списывает их (у товаров со вкусами — с нужного вкуса).
    Возвращает текст ошибки либо None. Вызывать под DATA_LOCK."""
    products_list = load_products()
    by_id = {p.get("id"): p for p in products_list}
    err = check_stock(items, by_id=by_id)
    if err:
        return err
    changed = False
    for pid, sizes in _lines_by_product(items).items():
        p = by_id.get(pid)
        if not p:
            continue
        if p.get("variants"):
            demand, _ = _variant_demand(p, sizes)
            for vname, qty in demand.items():
                v = find_variant(p, vname)
                if v is not None and v.get("stock") is not None:
                    v["stock"] = max(0, int(v["stock"]) - qty)
                    changed = True
            sync_variant_fields(p)
        elif p.get("stock") is not None:
            p["stock"] = max(0, int(p["stock"]) - sum(sizes.values()))
            changed = True
    if changed:
        save_products(products_list)
    return None


def shift_stock(items, sign):
    """Возвращает (sign=+1) или снова списывает (sign=-1, не ниже нуля) остатки по позициям заказа — по вкусам, если они есть."""
    products_list = load_products()
    by_id = {p.get("id"): p for p in products_list}
    changed = False
    for pid, sizes in _lines_by_product(items).items():
        p = by_id.get(pid)
        if not p:
            continue
        if p.get("variants"):
            demand, _ = _variant_demand(p, sizes)      # вкус, которого уже нет, просто пропускаем
            for vname, qty in demand.items():
                v = find_variant(p, vname)
                if v is not None and v.get("stock") is not None:
                    v["stock"] = max(0, int(v["stock"]) + sign * qty)
                    changed = True
            sync_variant_fields(p)
        elif p.get("stock") is not None:
            p["stock"] = max(0, int(p["stock"]) + sign * sum(sizes.values()))
            changed = True
    if changed:
        save_products(products_list)


def order_item_line(i):
    """Строка позиции заказа: для товаров со вкусами — «вкус: …», иначе — вариант в скобках."""
    name, qty = i.get("name", "—"), i.get("qty", 1)
    if i.get("flavor"):
        return f"· {name} — вкус: {i['flavor']} × {qty}"
    return f"· {name} ({i.get('size') or '—'}) × {qty}"


def sanitize_old_price(raw):
    if raw in (None, ""):
        return None
    try:
        v = int(float(raw))
    except (TypeError, ValueError):
        return None
    return v if v > 0 else None


def sanitize_cost_price(raw):
    """Закупочная цена: число >= 0 (до 2 знаков) либо None, если не задана/некорректна."""
    if raw is None or (isinstance(raw, str) and not raw.strip()) or isinstance(raw, bool):
        return None
    try:
        v = round(float(str(raw).replace(",", ".").replace(" ", "")), 2)
    except (TypeError, ValueError):
        return None
    if v != v or v < 0 or v > 100_000_000:      # NaN / отрицательные / абсурдные значения
        return None
    return int(v) if v.is_integer() else v


def sanitize_fee(raw):
    """Цена доставки района: число >= 0 (до 2 знаков) либо None, если некорректна."""
    v = sanitize_cost_price(raw)
    return v if v is not None and v <= 100_000 else None


def _num(v):
    return int(v) if float(v).is_integer() else round(float(v), 2)


def public_product(p):
    """Товар для витрины: закупочная цена и прибыль покупателям не показываются."""
    return {k: v for k, v in p.items() if k not in ("cost_price", "unit_profit")}


def admin_product(p):
    """Товар для админ-панели: + прибыль с единицы (цена продажи − закупочная)."""
    d = dict(p)
    cost = sanitize_cost_price(p.get("cost_price"))
    d["cost_price"] = cost
    d["unit_profit"] = _num(float(p.get("price") or 0) - cost) if cost is not None else None
    return d


def public_order(o):
    """Заказ для покупателя: без закупочных цен и прибыли."""
    d = {k: v for k, v in o.items() if k not in ("profit_total", "profit_complete", "receipt_token")}
    d["status_history"] = [{"status": h["status"], "label": h["label"], "at": h["at"]} for h in order_history(o)]
    d["items"] = [{k: v for k, v in i.items() if k not in ("cost_price", "unit_profit", "profit")}
                  if isinstance(i, dict) else i for i in (o.get("items") or [])]
    return d


def admin_order(o, cost_by_id=None):
    """Заказ для админ-панели: прибыль по каждой позиции и общая прибыль заказа.
    Прибыль позиции = (цена продажи − закупочная) × количество. Закупочная берётся из снимка в заказе,
    а для старых заказов (без снимка) — из текущей карточки товара. Данные в базу не пишутся."""
    if cost_by_id is None:
        cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in load_products()}
    d = {k: v for k, v in o.items() if k != "receipt_token"}
    items, total, complete = [], 0.0, True
    for i in (o.get("items") or []):
        if not isinstance(i, dict):
            items.append(i)
            continue
        it = dict(i)
        cost = sanitize_cost_price(it.get("cost_price"))
        if cost is None:
            try:
                cost = cost_by_id.get(int(it.get("id")))
            except (TypeError, ValueError):
                cost = None
        try:
            price = float(it.get("price") or 0)
            qty = int(it.get("qty") or 1)
        except (TypeError, ValueError):
            price, qty = 0.0, 1
        it["cost_price"] = cost
        if cost is None:
            it["unit_profit"] = None
            it["profit"] = None
            complete = False
        else:
            it["unit_profit"] = _num(price - cost)
            it["profit"] = _num((price - cost) * qty)
            total += (price - cost) * qty
        items.append(it)
    d["items"] = items
    d["status_history"] = order_history(o)
    d["profit_total"] = _num(round(total, 2))
    d["profit_complete"] = complete        # False — у части товаров закупочная цена не задана
    return d


# --- Промокоды -----------------------------------------------------------

def sanitize_positive_int(raw):
    """Возвращает положительное целое либо None, если значение не задано/некорректно."""
    if raw in (None, ""):
        return None
    try:
        v = int(float(raw))
    except (TypeError, ValueError):
        return None
    return v if v > 0 else None


def find_promo_by_code(code):
    code_norm = (code or "").strip().upper()
    if not code_norm:
        return None
    promos = load_promos()
    return next((p for p in promos if p.get("code") == code_norm), None)


def validate_promo_for_use(promo, subtotal, customer_chat_id=None):
    """Проверяет, что промокод можно применить к заказу на сумму subtotal.
    Возвращает текст ошибки либо None, если всё в порядке."""
    if not promo:
        return "Промокод не найден"
    if not promo.get("active", True):
        return "Промокод больше не активен"
    max_uses = promo.get("max_uses")
    if max_uses is not None and int(promo.get("used_count") or 0) >= int(max_uses):
        return "Лимит использований промокода исчерпан"
    min_total = promo.get("min_total")
    if min_total is not None and subtotal < int(min_total):
        return f"Промокод действует от суммы заказа {fmt_price(min_total)}"
    if customer_chat_id and has_customer_used_promo(promo.get("code"), customer_chat_id):
        return "Вы уже использовали этот промокод"
    return None


def has_customer_used_promo(promo_code, customer_chat_id):
    """Проверяет, применял ли этот покупатель данный промокод ранее
    (отменённые заказы не считаются использованием)."""
    if not promo_code or not customer_chat_id:
        return False
    orders = load_orders()
    return any(
        o.get("promo_code") == promo_code
        and o.get("customer_chat_id") == customer_chat_id
        and o.get("status") not in CANCEL_STATUSES
        for o in orders
    )


def compute_promo_discount(promo, subtotal):
    if promo.get("type") == "percent":
        discount = subtotal * float(promo.get("value") or 0) / 100.0
    else:
        discount = float(promo.get("value") or 0)
    discount = max(0.0, min(discount, subtotal))
    return int(round(discount))


# --- Статусы заказа и их связь со складом/баллами ------------------------
# new / contacted  — «в обработке»: остатки НЕ списаны, кешбэк не начислен (баллы к оплате зарезервированы)
# accepted / done  — «принят»: остатки списаны, кешбэк начислен
# rejected / cancelled — «отклонён» / «отменён»: остатки не списаны, баллы возвращены
# courier — «передан курьеру»: как и «принят», товар уже списан со склада
PENDING_STATUSES = {"new", "contacted"}
ACCEPTED_STATUSES = {"accepted", "courier", "done"}
CANCEL_STATUSES = {"rejected", "cancelled", "payment_failed"}
ALL_STATUSES = PENDING_STATUSES | ACCEPTED_STATUSES | CANCEL_STATUSES


def _cb_credited(o):
    """Начислен ли кешбэк. У старых заказов флага нет: там кешбэк начислялся сразу вместе со списанием баллов."""
    return bool(o.get("cashback_credited", o.get("loyalty_applied")))


def apply_order_status(o, target):
    """Переводит заказ в статус target и приводит склад и баллы в соответствие.
    Возвращает текст ошибки (заказ при этом не меняется) либо None. Вызывать под DATA_LOCK;
    после успеха вызывающий сохраняет список заказов."""
    tg = o.get("customer_chat_id")
    items = o.get("items") or []
    spend = int(o.get("points_spent") or 0)
    cb = int(o.get("cashback") or 0)
    total = o.get("total") or 0

    have_cb = _cb_credited(o)
    o["cashback_credited"] = have_cb                       # зафиксировать для старых заказов
    have_spend = bool(o.get("loyalty_applied"))
    have_stock = bool(o.get("stock_deducted"))

    want_spend = target not in CANCEL_STATUSES
    want_hold = target in ACCEPTED_STATUSES

    # 1) сначала то, что может не получиться
    spend_acquired = False
    if want_spend and not have_spend and tg:
        try:
            loyalty_apply(tg, spend, 0, 0, f"Оплата баллами, заказ CD-{o.get('id')}")
        except ValueError:
            return "У клиента не хватает баллов, чтобы возобновить заказ"
        spend_acquired = True
        o["loyalty_applied"] = True
    if want_hold and not have_stock:
        err = reserve_stock(items)
        if err:
            if spend_acquired:
                loyalty_revert(tg, spend, 0, 0, f"Возврат баллов, заказ CD-{o.get('id')}")
                o["loyalty_applied"] = False
            return err
        o["stock_deducted"] = True

    # 2) затем освобождение
    if not want_hold and have_stock:
        shift_stock(items, +1)
        o["stock_deducted"] = False
    if tg:
        if want_hold and not have_cb:
            loyalty_apply(tg, 0, cb, total, f"Кешбэк за заказ CD-{o.get('id')}")
            o["cashback_credited"] = True
        elif not want_hold and have_cb:
            loyalty_revert(tg, 0, cb, total, f"Отмена кешбэка, заказ CD-{o.get('id')}")
            o["cashback_credited"] = False
        if not want_spend and o.get("loyalty_applied"):
            loyalty_revert(tg, spend, 0, 0, f"Возврат баллов, заказ CD-{o.get('id')}")
            o["loyalty_applied"] = False
    o["status"] = target
    return None


ORDER_STATUS_TEXT = {
    "new": "новый", "contacted": "в обработке", "accepted": "принят", "courier": "передан курьеру",
    "done": "выполнен", "rejected": "отклонён", "cancelled": "отменён",
    "payment_failed": "оплата не подтверждена",
}
STATUS_LABELS = {
    "new": "Новый", "contacted": "В обработке", "accepted": "Принят", "courier": "Передан курьеру",
    "done": "Выполнен", "rejected": "Отклонён", "cancelled": "Отменён",
    "payment_failed": "Оплата не подтверждена",
}
# статусы, которые администратор выставляет кнопками Telegram и в админке
ADMIN_FLOW_STATUSES = ("new", "accepted", "courier", "done", "cancelled")


def _now_iso():
    return datetime.now(timezone.utc).isoformat()


def order_history(o):
    """История статусов заказа: [{status, label, at, by}]. У старых заказов без истории
    известна только дата создания (статус «Новый»)."""
    hist = o.get("status_history")
    if not hist:
        hist = [{"status": "new", "at": o.get("created_at"), "by": "customer"}] if o.get("created_at") else []
    return [{"status": h.get("status"), "label": STATUS_LABELS.get(h.get("status"), h.get("status")),
             "at": h.get("at"), "by": h.get("by")} for h in hist]


def order_payment(o):
    """Блок оплаты заказа (order["payment"]) либо None у старых заказов без выбора способа оплаты."""
    p = o.get("payment")
    return p if isinstance(p, dict) and p.get("method") in PAY_METHOD_LABELS else None


def is_transfer_order(o):
    p = order_payment(o)
    return bool(p) and p["method"] == PAY_TRANSFER


def set_pay_status(o, status, by):
    """Меняет статус оплаты и пишет время изменения и историю. Возвращает True, если статус изменился.
    Вызывать под DATA_LOCK; сохранение заказа — на вызывающем."""
    p = order_payment(o)
    if not p or p.get("status") == status:
        return False
    now = _now_iso()
    p["status"] = status
    p["status_changed_at"] = now
    p.setdefault("history", []).append({"status": status, "at": now, "by": by})
    return True


def sync_payment_status(o, target, by):
    """Статус оплаты переводом меняется только решением администратора (статусом заказа):
    «Принят» → оплата подтверждена, «Оплата не подтверждена» → оплата не подтверждена.
    Автоматически по факту загрузки чека оплата никогда не подтверждается."""
    if not is_transfer_order(o):
        return
    if target in ACCEPTED_STATUSES:
        set_pay_status(o, "confirmed", by)
    elif target == "payment_failed":
        set_pay_status(o, "not_confirmed", by)


def set_order_status(o, target, by):
    """Меняет статус (склад и баллы — через apply_order_status) и пишет запись в историю.
    Возвращает (текст_ошибки | None, изменился_ли_статус). Вызывать под DATA_LOCK; сохранение — на вызывающем."""
    old = o.get("status")
    if target == old:
        return None, False
    err = apply_order_status(o, target)
    if err:
        return err, False
    sync_payment_status(o, target, by)
    hist = o.setdefault("status_history", [])
    if not hist and old == "new" and o.get("created_at"):
        hist.append({"status": "new", "at": o["created_at"], "by": "customer"})
    now = _now_iso()
    hist.append({"status": target, "at": now, "by": by})
    o["status_changed_at"] = now
    return None, True


def notify_customer_status(o):
    """Сообщение покупателю в Telegram о новом статусе заказа."""
    chat_id = o.get("customer_chat_id")
    if not chat_id:
        return
    st, oid = o.get("status"), o.get("id")
    label = STATUS_LABELS.get(st, st)
    sp, cb = int(o.get("points_spent") or 0), int(o.get("cashback") or 0)
    if st == "accepted" and is_transfer_order(o):
        text = (f"✅ Оплата подтверждена, заказ CD-{oid} принят!\n\nМы свяжемся с вами в этом чате."
                + (f"\nНачислен кешбэк: {cb} б." if cb else ""))
    elif st == "accepted":
        text = (f"✅ Ваш заказ CD-{oid} принят!\n\nМы свяжемся с вами в этом чате."
                + (f"\nНачислен кешбэк: {cb} б." if cb else ""))
    elif st == "payment_failed":
        text = (f"❌ Оплата заказа CD-{oid} не подтверждена, заказ не принят."
                + (f"\nСписанные баллы ({sp} б.) возвращены." if sp else "")
                + "\nЕсли вы уже перевели деньги — напишите менеджеру"
                + (f" {PAY_MANAGER}" if PAY_MANAGER else "") + " и приложите чек.")
    elif st == "courier":
        text = f"🚚 Ваш заказ CD-{oid} передан курьеру."
    elif st == "done":
        text = f"🎉 Ваш заказ CD-{oid} выполнен. Спасибо за покупку!"
    elif st == "rejected":
        text = (f"❌ К сожалению, заказ CD-{oid} отклонён."
                + (f"\nСписанные баллы ({sp} б.) возвращены." if sp else "")
                + "\nЕсли остались вопросы — напишите менеджеру.")
    elif st == "cancelled":
        text = (f"❌ Заказ CD-{oid} отменён."
                + (f"\nСписанные баллы ({sp} б.) возвращены." if sp else "")
                + "\nЕсли остались вопросы — напишите менеджеру.")
    else:
        text = f"ℹ️ Статус вашего заказа CD-{oid} изменён."
    try:
        bot.send_message(chat_id, f"{text}\n\nСтатус заказа: {label}")
    except Exception as e:
        log.warning("Не удалось уведомить покупателя о статусе заказа: %s", e)


def status_keyboard(order):
    """Кнопки смены статуса для администратора в Telegram (без текущего статуса)."""
    kb = types.InlineKeyboardMarkup()
    cur = order.get("status")
    btns = [types.InlineKeyboardButton(t, callback_data=f"ost:{code}:{order.get('id')}")
            for code, t in (("accepted", "✅ Принят"), ("courier", "🚚 Передан курьеру"),
                            ("done", "🏁 Выполнен"), ("cancelled", "❌ Отменён")) if code != cur]
    for i in range(0, len(btns), 2):
        kb.row(*btns[i:i + 2])
    return kb


def block_button(order_id, blocked):
    return types.InlineKeyboardButton(
        "✅ Разблокировать клиента" if blocked else "🚫 В чёрный список",
        callback_data=f"bl:{'del' if blocked else 'add'}:{order_id}")


def block_keyboard_for(order, kb=None):
    """Добавляет к клавиатуре кнопку блокировки клиента заказа (если известен его Telegram ID)."""
    kb = kb or types.InlineKeyboardMarkup()
    cid = order.get("customer_chat_id")
    if cid and cid not in ADMIN_CHAT_IDS:
        kb.row(block_button(order.get("id"), is_blocked(cid)))
    return kb


def order_keyboard(order_id, transfer=False, customer_chat_id=None):
    kb = types.InlineKeyboardMarkup()
    if transfer:
        # оплата переводом: решение по чеку принимает только администратор
        kb.row(types.InlineKeyboardButton("☑ Принять заказ / оплата подтверждена", callback_data=f"ord:ok:{order_id}"))
        kb.row(types.InlineKeyboardButton("❌ Отклонить оплату", callback_data=f"ord:no:{order_id}"))
    else:
        kb.row(
            types.InlineKeyboardButton("✅ Принять", callback_data=f"ord:ok:{order_id}"),
            types.InlineKeyboardButton("❌ Отклонить", callback_data=f"ord:no:{order_id}"),
        )
    if customer_chat_id and customer_chat_id not in ADMIN_CHAT_IDS:
        kb.row(block_button(order_id, is_blocked(customer_chat_id)))
    return kb


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.startswith("bl:"))
def on_blacklist_button(call: types.CallbackQuery):
    """Кнопка «🚫 В чёрный список» под заказом в Telegram администратора (и обратная — разблокировка)."""
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return
    try:
        _, action, raw_id = call.data.split(":")
        oid = int(raw_id)
        if action not in ("add", "del"):
            raise ValueError
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return
    order = next((o for o in load_orders() if o.get("id") == oid), None)
    cid = order.get("customer_chat_id") if order else None
    if not cid:
        bot.answer_callback_query(call.id, "У клиента нет Telegram ID — заблокировать нельзя", show_alert=True)
        return
    if action == "add":
        ok, err = block_user(cid, f"Заблокирован из заказа CD-{oid}", by="telegram",
                             username=order.get("customer_username"), name=order.get("name"))
        if not ok:
            bot.answer_callback_query(call.id, err, show_alert=True)
            return
        note = "🚫 Клиент в чёрном списке — мини-апп и бот для него закрыты"
    else:
        unblock_user(cid)
        note = "✅ Клиент разблокирован"
    bot.answer_callback_query(call.id, note, show_alert=False)
    try:                                   # перерисовываем кнопки: остальные остаются, меняется только эта
        new_kb = types.InlineKeyboardMarkup()
        for row in (getattr(call.message.reply_markup, "keyboard", None) or []):
            keep = [b for b in row if not (b.callback_data or "").startswith("bl:")]
            if keep:
                new_kb.row(*keep)
        new_kb.row(block_button(oid, action == "add"))
        bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=new_kb)
    except Exception as e:
        log.warning("Не удалось обновить кнопки блокировки: %s", e)


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.startswith("ord:"))
def on_order_moderation(call: types.CallbackQuery):
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return
    try:
        _, action, raw_id = call.data.split(":")
        oid = int(raw_id)
        if action not in ("ok", "no"):
            raise ValueError
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return

    def finish(note, kb=None):
        try:
            base = (call.message.text or "").split("\n\n📌")[0]
            bot.edit_message_text(f"{base}\n\n{note}", call.message.chat.id, call.message.message_id,
                                  reply_markup=kb)
        except Exception as e:
            log.warning("Не удалось обновить сообщение заказа: %s", e)

    with DATA_LOCK:
        orders = load_orders()
        order = next((o for o in orders if o.get("id") == oid), None)
        if order is None:
            bot.answer_callback_query(call.id, "Заказ не найден", show_alert=True)
            finish("ℹ️ Заказ не найден")
            return
        if order.get("status") not in PENDING_STATUSES:
            bot.answer_callback_query(call.id, "Этот заказ уже обработан")
            finish(f"ℹ️ Уже обработан: {ORDER_STATUS_TEXT.get(order.get('status'), order.get('status'))}")
            return
        transfer = is_transfer_order(order)
        try:
            if action == "ok":
                target = "accepted"
            else:
                target = "payment_failed" if transfer else "rejected"      # перевод: «Оплата не подтверждена»
            err, _changed = set_order_status(order, target, "telegram")
            if not err:
                save_orders(orders)
        except Exception:
            log.exception("Ошибка обработки заказа %s", oid)
            bot.answer_callback_query(call.id, "Ошибка базы данных, попробуйте ещё раз", show_alert=True)
            return
        if err:
            bot.answer_callback_query(call.id, err, show_alert=True)   # напр. не хватает остатка — кнопки остаются
            return
        accepted = action == "ok"

    bot.answer_callback_query(call.id, "Готово")
    if accepted:
        # дальше — кнопки «Передан курьеру / Выполнен / Отменён»
        finish("📌 Статус: Принят" + ("\n💳 Оплата подтверждена" if transfer else ""), status_keyboard(order))
    else:
        finish("❌ Оплата не подтверждена, заказ закрыт" if transfer else "❌ Заказ отклонён",
               block_keyboard_for(order))      # липовый чек: можно сразу в чёрный список
    notify_customer_status(order)


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.startswith("ost:"))
def on_order_status_button(call: types.CallbackQuery):
    """Смена статуса заказа кнопками в Telegram: принят / передан курьеру / выполнен / отменён."""
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return
    try:
        _, target, raw_id = call.data.split(":")
        oid = int(raw_id)
        if target not in ADMIN_FLOW_STATUSES:
            raise ValueError
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return

    with DATA_LOCK:
        orders = load_orders()
        order = next((o for o in orders if o.get("id") == oid), None)
        if order is None:
            bot.answer_callback_query(call.id, "Заказ не найден", show_alert=True)
            return
        try:
            err, changed = set_order_status(order, target, "telegram")
            if not err and changed:
                save_orders(orders)
        except Exception:
            log.exception("Ошибка смены статуса заказа %s", oid)
            bot.answer_callback_query(call.id, "Ошибка базы данных, попробуйте ещё раз", show_alert=True)
            return
        if err:
            bot.answer_callback_query(call.id, err, show_alert=True)
            return

    if not changed:
        bot.answer_callback_query(call.id, "Этот статус уже установлен")
        return
    bot.answer_callback_query(call.id, "Готово")
    try:
        base = (call.message.text or "").split("\n\n📌")[0].split("\n\n✅ Заказ принят")[0]
        note = f"{base}\n\n📌 Статус: {STATUS_LABELS.get(target, target)}"
        kb = None if target in ("done", "cancelled") else status_keyboard(order)
        bot.edit_message_text(note, call.message.chat.id, call.message.message_id, reply_markup=kb)
    except Exception as e:
        log.warning("Не удалось обновить сообщение заказа: %s", e)
    notify_customer_status(order)


# =====================================================================
#  РЕЙТИНГ ТОВАРОВ (1–5 звёзд)
#  • одна оценка на покупателя и товар: ключ — Telegram ID (уникальный индекс в базе);
#  • Telegram ID берётся только из подписанных данных мини-приложения (initData),
#    подпись проверяется на сервере по BOT_TOKEN — подделать чужой ID нельзя;
#  • свою оценку можно изменить (она заменяется, а не добавляется), количество оценок не растёт.
# =====================================================================

try:
    INITDATA_MAX_AGE = int(os.environ.get("INITDATA_MAX_AGE", str(7 * 24 * 3600)))   # сек; 0 — не проверять давность
except ValueError:
    INITDATA_MAX_AGE = 7 * 24 * 3600


def verify_telegram_init_data(init_data):
    """Проверяет подпись initData мини-приложения Telegram (HMAC-SHA256, ключ — от BOT_TOKEN).
    Возвращает словарь пользователя Telegram (id, first_name, username…) либо None."""
    if not init_data or not isinstance(init_data, str) or len(init_data) > 8192:
        return None
    pairs = dict(parse_qsl(init_data, keep_blank_values=True))
    received_hash = pairs.pop("hash", None)
    if not received_hash:
        return None
    check_string = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
    secret = hmac.new(b"WebAppData", BOT_TOKEN.encode("utf-8"), hashlib.sha256).digest()
    expected = hmac.new(secret, check_string.encode("utf-8"), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected, received_hash):
        return None
    try:
        auth_date = int(pairs.get("auth_date") or 0)
    except ValueError:
        return None
    if INITDATA_MAX_AGE > 0 and time.time() - auth_date > INITDATA_MAX_AGE:
        return None
    try:
        user = json.loads(pairs.get("user") or "")
        user["id"] = int(user.get("id"))
    except (TypeError, ValueError, AttributeError):
        return None
    return user if user["id"] > 0 else None


def require_tg_user():
    user = verify_telegram_init_data(request.headers.get("X-Telegram-Init-Data", ""))
    if user is None:
        abort(401, description="Не удалось подтвердить Telegram-аккаунт. "
                               "Закройте магазин и откройте его заново из Telegram.")
    return user


# =====================================================================
#  ЧЁРНЫЙ СПИСОК (АНТИ-СКАМ)
# =====================================================================

BLACKLIST_TTL = 15                          # сек: как часто кэш сверяется с базой
_BL = {"ids": frozenset(), "ts": 0.0}
_BL_LOCK = threading.Lock()


def blocked_ids(force=False):
    """Множество заблокированных Telegram ID (кэш на BLACKLIST_TTL секунд).
    Ошибка базы не должна ронять магазин: тогда работаем по последнему известному списку."""
    now = time.time()
    if not force and now - _BL["ts"] < BLACKLIST_TTL:
        return _BL["ids"]
    with _BL_LOCK:
        if not force and time.time() - _BL["ts"] < BLACKLIST_TTL:
            return _BL["ids"]
        try:
            with DocSession() as db:
                _BL["ids"] = frozenset(int(t) for (t,) in db.query(BlockedUser.telegram_id).all())
        except Exception:
            log.exception("Не удалось загрузить чёрный список")
        _BL["ts"] = time.time()
        return _BL["ids"]


def is_blocked(tg_id):
    try:
        tg_id = int(tg_id)
    except (TypeError, ValueError):
        return False
    if tg_id <= 0 or tg_id in ADMIN_CHAT_IDS:       # администраторов заблокировать нельзя
        return False
    return tg_id in blocked_ids()


def _clean_reason(raw):
    return " ".join(str(raw or "").split())[:200]


def lookup_customer(tg_id):
    """Что магазин знает о человеке: (username, имя) из бота и заказов."""
    username, name = None, ""
    try:
        with DocSession() as db:
            bu = db.query(BotUser).filter(BotUser.telegram_id == tg_id).first()
            if bu is not None:
                username, name = bu.username, bu.first_name or ""
    except Exception:
        log.exception("lookup_customer")
    if not username or not name:
        try:
            for o in sorted(load_orders(), key=lambda x: x.get("id", 0), reverse=True):
                if o.get("customer_chat_id") == tg_id:
                    username = username or o.get("customer_username")
                    name = name or o.get("name") or ""
                    break
        except Exception:
            log.exception("lookup_customer orders")
    return username, (name or "")[:64]


def block_user(tg_id, reason="", by="admin", username=None, name=None):
    """Возвращает (ok, error_text). Идемпотентно: повторная блокировка обновляет причину."""
    try:
        tg_id = int(tg_id)
    except (TypeError, ValueError):
        return False, "Некорректный Telegram ID"
    if tg_id <= 0:
        return False, "Некорректный Telegram ID"
    if tg_id in ADMIN_CHAT_IDS:
        return False, "Нельзя заблокировать администратора магазина"
    found_user, found_name = lookup_customer(tg_id)
    username = (username or found_user or "").lstrip("@")[:64] or None
    name = (name or found_name or "")[:64] or None
    try:
        with DocSession() as db:
            row = db.query(BlockedUser).filter(BlockedUser.telegram_id == tg_id).first()
            if row is None:
                db.add(BlockedUser(telegram_id=tg_id, username=username, first_name=name,
                                   reason=_clean_reason(reason) or None, blocked_by=by))
            else:
                row.reason = _clean_reason(reason) or row.reason
                row.username = username or row.username
                row.first_name = name or row.first_name
            db.commit()
    except IntegrityError:
        pass                                          # параллельный запрос уже добавил
    except Exception:
        log.exception("Не удалось заблокировать %s", tg_id)
        return False, "Ошибка базы данных, попробуйте ещё раз"
    blocked_ids(force=True)
    return True, ""


def unblock_user(tg_id):
    try:
        with DocSession() as db:
            n = db.query(BlockedUser).filter(BlockedUser.telegram_id == int(tg_id)).delete(synchronize_session=False)
            db.commit()
    except Exception:
        log.exception("Не удалось разблокировать %s", tg_id)
        return False
    blocked_ids(force=True)
    return n > 0


def _claimed_tg_ids():
    """Все Telegram ID, которыми представился запрос: подпись initData (надёжно),
    а также id из тела/параметров (клиент может подставить любой — но для отказа этого достаточно)."""
    ids = set()
    u = verify_telegram_init_data(request.headers.get("X-Telegram-Init-Data", ""))
    if u:
        ids.add(u["id"])

    def add(v):
        try:
            v = int(v)
            if v > 0:
                ids.add(v)
        except (TypeError, ValueError):
            pass
    for k in ("tg_id", "telegram_id"):
        add(request.args.get(k))
    if request.method in ("POST", "PUT", "DELETE") and request.mimetype == "application/json" \
            and (request.content_length or 0) <= 1024 * 1024:
        data = request.get_json(force=True, silent=True)
        if isinstance(data, dict):
            tu = data.get("tg_user")
            if isinstance(tu, dict):
                add(tu.get("id"))
            for k in ("tg_id", "telegram_id", "customer_chat_id"):
                add(data.get(k))
    return ids


BLOCKED_MESSAGE = "Доступ к магазину для этого аккаунта закрыт."


@app.before_request
def blacklist_gate():
    """Заблокированным не отвечает ни один клиентский API (админский API и вебхук не затрагиваются)."""
    p = request.path
    if not p.startswith("/api/") or p.startswith("/api/admin"):
        return None
    try:
        if any(is_blocked(i) for i in _claimed_tg_ids()):
            return jsonify({"error": BLOCKED_MESSAGE, "blocked": True}), 403
    except Exception:
        log.exception("blacklist_gate")
    return None


@app.route("/api/access", methods=["GET"])
def access_check():
    """Мини-апп спрашивает при запуске. Заблокированного отсекает blacklist_gate (403 + blocked)."""
    return jsonify({"blocked": False})


def _tg_display_name(user):
    name = " ".join(str(x) for x in (user.get("first_name"), user.get("last_name")) if x)
    name = " ".join(name.split())[:64]
    return name or "Покупатель"


def _iso(dt):
    if dt is not None and dt.tzinfo is None:          # SQLite отдаёт время без пояса
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.isoformat() if dt else None


def rating_stats(product_id=None):
    """{id товара: (средняя оценка с одним знаком, число оценок)}."""
    with DocSession() as db:
        q = db.query(ProductRating.product_id, func.avg(ProductRating.rating), func.count(ProductRating.id))
        if product_id is not None:
            q = q.filter(ProductRating.product_id == product_id)
        rows = q.group_by(ProductRating.product_id).all()
    return {int(pid): (round(float(avg), 1), int(cnt)) for pid, avg, cnt in rows}


def rating_for(product_id):
    return rating_stats(product_id).get(int(product_id), (0, 0))


def delete_ratings_for_product(product_id):
    """Удаляет все оценки товара, возвращает их количество."""
    with DocSession() as db:
        try:
            n = db.query(ProductRating).filter(ProductRating.product_id == product_id) \
                  .delete(synchronize_session=False)
            db.commit()
            return n
        except Exception:
            db.rollback()
            raise


@app.route("/api/ratings/mine", methods=["GET"])
def my_ratings():
    """Все оценки текущего покупателя: {"ratings": {"<id товара>": 1..5}}."""
    user = require_tg_user()
    try:
        with DocSession() as db:
            rows = db.query(ProductRating.product_id, ProductRating.rating) \
                     .filter(ProductRating.telegram_id == user["id"]).all()
    except Exception:
        log.exception("Не удалось загрузить оценки покупателя")
        return jsonify({"error": "Не удалось загрузить оценки"}), 500
    resp = jsonify({"ratings": {str(pid): int(r) for pid, r in rows}})
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/products/<int:pid>/rating", methods=["POST"])
def rate_product(pid):
    """Поставить или изменить свою оценку товара. Тело: {"rating": 1..5}."""
    user = require_tg_user()
    data = request.get_json(force=True, silent=True) or {}
    raw = data.get("rating")
    try:
        if isinstance(raw, bool):
            raise ValueError
        rating = int(raw)
        if float(raw) != rating:                     # 4.5 и т.п. не принимаем
            raise ValueError
    except (TypeError, ValueError):
        abort(400, description="Поставьте оценку от 1 до 5")
    if not 1 <= rating <= 5:
        abort(400, description="Оценка должна быть от 1 до 5")

    with DocSession() as db:
        if db.get(Product, pid) is None:
            abort(404, description="Товар не найден")

    name = _tg_display_name(user)
    username = re.sub(r"[^A-Za-z0-9_]", "", str(user.get("username") or ""))[:64] or None
    now = datetime.now(timezone.utc)
    q_filter = (ProductRating.product_id == pid, ProductRating.telegram_id == user["id"])
    updated = False
    try:
        with DocSession() as db:
            row = db.query(ProductRating).filter(*q_filter).first()
            if row is None:
                db.add(ProductRating(product_id=pid, telegram_id=user["id"], author_name=name,
                                     username=username, rating=rating, created_at=now, updated_at=now))
                try:
                    db.commit()
                except IntegrityError:               # параллельный запрос успел создать оценку — обновим её
                    db.rollback()
                    row = db.query(ProductRating).filter(*q_filter).first()
                    if row is None:
                        raise
                    updated = True
            else:
                updated = True
            if updated:
                row.rating, row.author_name, row.username, row.updated_at = rating, name, username, now
                db.commit()
        avg, count = rating_for(pid)
    except Exception:
        log.exception("Не удалось сохранить оценку товара %s", pid)
        return jsonify({"error": "Не удалось сохранить оценку, попробуйте ещё раз"}), 500
    return jsonify({"ok": True, "product_id": pid, "my_rating": rating, "updated": updated,
                    "rating_avg": avg, "rating_count": count})


RATINGS_ADMIN_LIMIT = 500


@app.route("/api/admin/ratings", methods=["GET"])
def admin_get_ratings():
    """Оценки товаров для админки: список (новые сверху, можно ?product_id=) и сводка по товарам."""
    require_admin()
    raw_pid = (request.args.get("product_id") or "").strip()
    try:
        pid = int(raw_pid) if raw_pid else None
    except ValueError:
        abort(400, description="Некорректный product_id")
    names = {p.get("id"): p.get("name") for p in load_products()}

    def pname(i):
        return names.get(i) or f"Товар #{i} (удалён)"

    try:
        with DocSession() as db:
            q = db.query(ProductRating)
            if pid is not None:
                q = q.filter(ProductRating.product_id == pid)
            total = q.count()
            rows = q.order_by(ProductRating.updated_at.desc(), ProductRating.id.desc()) \
                    .limit(RATINGS_ADMIN_LIMIT).all()
            items = [{
                "id": r.id, "product_id": r.product_id, "product_name": pname(r.product_id),
                "telegram_id": r.telegram_id, "author_name": r.author_name or "", "username": r.username or "",
                "rating": r.rating, "created_at": _iso(r.created_at), "updated_at": _iso(r.updated_at),
            } for r in rows]
        stats = rating_stats()
    except Exception:
        log.exception("Не удалось загрузить оценки для админ-панели")
        return jsonify({"error": "Не удалось загрузить оценки"}), 500
    summary = [{"product_id": k, "product_name": pname(k), "avg": a, "count": c} for k, (a, c) in stats.items()]
    summary.sort(key=lambda s: (-s["count"], s["product_name"]))
    return jsonify({"ratings": items, "total": total, "limit": RATINGS_ADMIN_LIMIT, "summary": summary})


@app.route("/api/admin/ratings/<int:rid>", methods=["DELETE"])
def admin_delete_rating(rid):
    """Удаляет одну оценку (покупатель после этого сможет оценить товар заново)."""
    require_admin()
    with DocSession() as db:
        row = db.get(ProductRating, rid)
        if row is None:
            abort(404, description="Оценка не найдена")
        pid = row.product_id
        try:
            db.delete(row)
            db.commit()
        except Exception:
            db.rollback()
            log.exception("Не удалось удалить оценку %s", rid)
            return jsonify({"error": "Не удалось удалить оценку"}), 500
    avg, count = rating_for(pid)
    return jsonify({"ok": True, "product_id": pid, "rating_avg": avg, "rating_count": count})


@app.route("/api/admin/products/<int:pid>/ratings", methods=["DELETE"])
def admin_reset_product_ratings(pid):
    """Сбрасывает все оценки товара (например, при накрутке)."""
    require_admin()
    try:
        deleted = delete_ratings_for_product(pid)
    except Exception:
        log.exception("Не удалось сбросить оценки товара %s", pid)
        return jsonify({"error": "Не удалось сбросить оценки"}), 500
    return jsonify({"ok": True, "product_id": pid, "deleted": deleted, "rating_avg": 0, "rating_count": 0})



# =====================================================================
#  РАССЫЛКИ: учёт тех, кто запускал бота, и массовая отправка из админки
# =====================================================================

def register_bot_user(user):
    """Запоминает человека, написавшего боту (идемпотентно). Любая ошибка глушится — бот не должен падать."""
    try:
        if user is None or getattr(user, "is_bot", False):
            return
        tg_id = int(user.id)
        if tg_id <= 0:
            return
        now = datetime.now(timezone.utc)
        with DocSession() as db:
            try:
                row = db.query(BotUser).filter(BotUser.telegram_id == tg_id).first()
                if row is None:
                    db.add(BotUser(telegram_id=tg_id, username=(user.username or None),
                                   first_name=(user.first_name or "")[:64], first_seen=now, last_seen=now))
                else:
                    row.last_seen = now
                    row.is_blocked = False          # раз пишет — значит бот не заблокирован
                    if user.username:
                        row.username = user.username
                    if user.first_name:
                        row.first_name = user.first_name[:64]
                db.commit()
            except IntegrityError:
                db.rollback()                       # параллельный апдейт успел вставить строку
            except Exception:
                db.rollback()
                raise
    except Exception:
        log.exception("Не удалось сохранить пользователя бота")


def _set_user_blocked(tg_id, blocked):
    try:
        with DocSession() as db:
            db.query(BotUser).filter(BotUser.telegram_id == tg_id).update(
                {"is_blocked": bool(blocked)}, synchronize_session=False)
            db.commit()
    except Exception:
        log.exception("Не удалось обновить статус пользователя %s", tg_id)


def backfill_bot_users_once(flag="bot_users_backfill_v1"):
    """Разово переносит в bot_users всех, кого магазин уже знает (заказы, отзывы, вопросы, баллы, оценки):
    они точно запускали бота раньше, чем появился учёт. Дальше база наполняется сама."""
    try:
        with DocSession() as db:
            if db.get(Meta, flag) is not None:
                return
        ids = set()
        for o in _load_docs(Order):
            try:
                if o.get("customer_chat_id"):
                    ids.add(int(o["customer_chat_id"]))
            except (TypeError, ValueError):
                pass
        for q in _load_docs(Question):
            for k in ("customer_chat_id", "chat_id", "telegram_id"):
                try:
                    if q.get(k):
                        ids.add(int(q[k]))
                except (TypeError, ValueError):
                    pass
        with DocSession() as db:
            for model in (Review, LoyaltyUser, ProductRating):
                for (tid,) in db.query(model.telegram_id).distinct().all():
                    if tid:
                        ids.add(int(tid))
            ids = {i for i in ids if i > 0}
            known = {t for (t,) in db.query(BotUser.telegram_id).all()}
            now = datetime.now(timezone.utc)
            for tid in ids - known:
                db.add(BotUser(telegram_id=tid, first_seen=now, last_seen=now))
            db.add(Meta(key=flag, value=str(len(ids))))
            db.commit()
        log.info("Рассылки: в список получателей добавлено %s известных покупателей", len(ids))
    except Exception:
        log.exception("Не удалось перенести покупателей в список рассылки")


@bot.my_chat_member_handler()
def on_my_chat_member(update: types.ChatMemberUpdated):
    """Telegram сообщает, когда человек блокирует бота или разблокирует его."""
    try:
        if update.chat.type != "private":
            return
        status = update.new_chat_member.status
        if status == "kicked":
            _set_user_blocked(update.chat.id, True)
        elif status == "member":
            register_bot_user(update.from_user)
            _set_user_blocked(update.chat.id, False)
    except Exception:
        log.exception("my_chat_member")


BROADCAST_RATE = 25                 # сообщений в секунду (лимит Telegram — около 30)
BROADCAST_TEXT_MAX = 4000
BROADCAST_CAPTION_MAX = 1024
_BC_CANCEL = set()                  # id рассылок, которые просят остановить
_BC_LOCK = threading.Lock()
_BC_ALLOWED_TAGS = ("b", "strong", "i", "em", "u", "ins", "s", "strike", "del", "code", "pre", "tg-spoiler")


def broadcast_html(text):
    """Безопасный HTML для Telegram: всё экранируем, затем возвращаем только разрешённые теги
    (<b>, <i>, <u>, <s>, <code>, <a href="https://…">). Пользовательский ввод не может сломать разметку."""
    import html as _html
    s = _html.escape(text or "", quote=False)
    for t in _BC_ALLOWED_TAGS:
        s = re.sub(r"&lt;(/?)%s&gt;" % re.escape(t), r"<\1%s>" % t, s, flags=re.I)
    s = re.sub(r'&lt;a\s+href=(?:"|&quot;)(https?://[^\s"<>&]+?)(?:"|&quot;)&gt;', r'<a href="\1">', s, flags=re.I)
    s = re.sub(r"&lt;/a&gt;", "</a>", s, flags=re.I)
    return s


def _strip_tags(s):
    return re.sub(r"</?[a-zA-Z-]+[^>]*>", "", s or "")


def broadcast_keyboard(bc):
    mode = bc.get("button_mode") or "catalog"
    if mode == "none":
        return None
    kb = types.InlineKeyboardMarkup()
    label = (bc.get("button_text") or "").strip() or ("🛒 Открыть каталог" if mode == "catalog" else "Подробнее")
    if mode == "catalog":
        if not BASE_URL:
            return None
        kb.add(types.InlineKeyboardButton(text=label, web_app=types.WebAppInfo(url=BASE_URL + "/")))
    else:
        url = (bc.get("button_url") or "").strip()
        if not url:
            return None
        kb.add(types.InlineKeyboardButton(text=label, url=url))
    return kb


def _load_broadcast_photo(image):
    """Возвращает то, что можно передать в send_photo: (bytes) для фото из базы, str — для внешней ссылки."""
    if not image:
        return None
    if image.startswith("/uploads/"):
        name = image.rsplit("/", 1)[-1]
        with DocSession() as db:
            img = db.get(StoredImage, name)
            if img is None:
                return None
            return (name, bytes(img.data))
    return image


class _BcSender:
    """Отправляет одно и то же сообщение многим людям. Фото загружается один раз, дальше — по file_id."""

    def __init__(self, bc, sender_bot):
        self.bot = sender_bot
        self.kb = broadcast_keyboard(bc)
        self.text = broadcast_html(bc.get("text") or "")
        self.plain = _strip_tags(bc.get("text") or "")
        photo = _load_broadcast_photo(bc.get("image"))
        self.photo = photo
        self.file_id = None
        self.long_text = len(self.plain) > BROADCAST_CAPTION_MAX

    def _photo_arg(self):
        if self.file_id:
            return self.file_id
        if isinstance(self.photo, tuple):
            import io as _io
            bio = _io.BytesIO(self.photo[1])
            bio.name = self.photo[0]
            return bio
        return self.photo

    def _send_photo(self, chat_id, caption, markup):
        for parse_mode, cap in (("HTML", caption), (None, _strip_tags(caption))):
            try:
                msg = self.bot.send_photo(chat_id, self._photo_arg(), caption=cap or None,
                                          parse_mode=parse_mode, reply_markup=markup)
                if not self.file_id and getattr(msg, "photo", None):
                    self.file_id = msg.photo[-1].file_id
                return
            except telebot.apihelper.ApiTelegramException as e:
                if parse_mode == "HTML" and e.error_code == 400 and "parse entities" in str(e).lower():
                    continue
                raise

    def _send_text(self, chat_id, text, markup):
        try:
            self.bot.send_message(chat_id, text, parse_mode="HTML", reply_markup=markup,
                                  disable_web_page_preview=True)
        except telebot.apihelper.ApiTelegramException as e:
            if e.error_code == 400 and "parse entities" in str(e).lower():
                self.bot.send_message(chat_id, self.plain, reply_markup=markup, disable_web_page_preview=True)
            else:
                raise

    def send(self, chat_id):
        if self.photo is not None and not self.long_text:
            self._send_photo(chat_id, self.text, self.kb)
        elif self.photo is not None:           # текст длиннее подписи к фото: фото, затем текст с кнопкой
            self._send_photo(chat_id, "", None)
            self._send_text(chat_id, self.text, self.kb)
        else:
            self._send_text(chat_id, self.text, self.kb)


def _bc_classify(err):
    """blocked — человек недоступен (блок/удалён); retry — подождать; fail — прочая ошибка."""
    code = getattr(err, "error_code", None)
    desc = str(err).lower()
    if code == 429:
        try:
            wait = int(getattr(err, "result_json", {}).get("parameters", {}).get("retry_after", 5))
        except Exception:
            wait = 5
        return "retry", min(max(wait, 1), 60)
    if code == 403 or (code == 400 and any(x in desc for x in ("chat not found", "user is deactivated", "bot was blocked"))):
        return "blocked", 0
    return "fail", 0


def _bc_update(bc_id, **fields):
    try:
        with DocSession() as db:
            db.query(Broadcast).filter(Broadcast.id == bc_id).update(fields, synchronize_session=False)
            db.commit()
    except Exception:
        log.exception("Не удалось обновить ход рассылки %s", bc_id)


def _run_broadcast(bc_id, snapshot, recipients):
    """Фоновая отправка: ~25 сообщений в секунду, паузы при 429, блокировки помечаются в bot_users."""
    sent = failed = blocked = 0
    status = "done"
    try:
        sender = _BcSender(snapshot, telebot.TeleBot(BOT_TOKEN, threaded=False))
        interval = 1.0 / BROADCAST_RATE
        for n, tg_id in enumerate(recipients, 1):
            if bc_id in _BC_CANCEL:
                status = "cancelled"
                break
            started = time.time()
            for attempt in range(3):
                try:
                    sender.send(tg_id)
                    sent += 1
                    break
                except telebot.apihelper.ApiTelegramException as e:
                    kind, wait = _bc_classify(e)
                    if kind == "retry" and attempt < 2:
                        time.sleep(wait)
                        continue
                    if kind == "blocked":
                        blocked += 1
                        _set_user_blocked(tg_id, True)
                    else:
                        failed += 1
                        log.warning("Рассылка %s: ошибка для %s: %s", bc_id, tg_id, e)
                    break
                except Exception:
                    failed += 1
                    log.exception("Рассылка %s: сбой отправки для %s", bc_id, tg_id)
                    break
            if n % 20 == 0:
                _bc_update(bc_id, sent=sent, failed=failed, blocked=blocked)
            spare = interval - (time.time() - started)
            if spare > 0:
                time.sleep(spare)
    except Exception:
        log.exception("Рассылка %s остановилась из-за ошибки", bc_id)
        status = "interrupted"
    finally:
        _BC_CANCEL.discard(bc_id)
        _bc_update(bc_id, sent=sent, failed=failed, blocked=blocked, status=status,
                   finished_at=datetime.now(timezone.utc))


def mark_stale_broadcasts():
    """Если сервер перезапустился посреди рассылки, поток исчез — не оставляем её «идущей»."""
    try:
        with DocSession() as db:
            db.query(Broadcast).filter(Broadcast.status == "running").update(
                {"status": "interrupted", "finished_at": datetime.now(timezone.utc)}, synchronize_session=False)
            db.commit()
    except Exception:
        log.exception("Не удалось обновить зависшие рассылки")


def _bc_out(b):
    def iso(d):
        if d is None:
            return None
        return (d.replace(tzinfo=timezone.utc) if d.tzinfo is None else d).isoformat()
    return {"id": b.id, "text": b.text, "image": b.image or "", "button_mode": b.button_mode,
            "button_text": b.button_text or "", "button_url": b.button_url or "", "status": b.status,
            "total": b.total, "sent": b.sent, "failed": b.failed, "blocked": b.blocked,
            "created_at": iso(b.created_at), "finished_at": iso(b.finished_at)}


def _bc_clean(data):
    """Проверяет и нормализует тело запроса рассылки."""
    text = str(data.get("text") or "").strip()
    image = sanitize_ann_image(data.get("image"))
    if not text and not image:
        abort(400, description="Добавьте текст или фото")
    if len(text) > BROADCAST_TEXT_MAX:
        abort(400, description=f"Текст слишком длинный (максимум {BROADCAST_TEXT_MAX} символов)")
    mode = str(data.get("button_mode") or "catalog")
    if mode not in ("catalog", "link", "none"):
        abort(400, description="Некорректный тип кнопки")
    button_text = " ".join(str(data.get("button_text") or "").split())[:64]
    button_url = ""
    if mode == "link":
        button_url = sanitize_ann_link(data.get("button_url"))
        if not button_url:
            abort(400, description="Укажите ссылку для кнопки")
    if mode == "catalog" and not BASE_URL:
        abort(400, description="Кнопка каталога недоступна: не задан WEBHOOK_URL")
    return {"text": text, "image": image, "button_mode": mode,
            "button_text": button_text, "button_url": button_url}


@app.route("/api/admin/broadcasts/stats", methods=["GET"])
def admin_broadcast_stats():
    require_admin()
    with DocSession() as db:
        total = db.query(func.count(BotUser.id)).scalar() or 0
        blocked = db.query(func.count(BotUser.id)).filter(BotUser.is_blocked.is_(True)).scalar() or 0
    return jsonify({"total": total, "active": total - blocked, "blocked": blocked})


@app.route("/api/admin/broadcasts", methods=["GET"])
def admin_get_broadcasts():
    require_admin()
    with DocSession() as db:
        rows = db.query(Broadcast).order_by(Broadcast.id.desc()).limit(30).all()
        return jsonify([_bc_out(b) for b in rows])


@app.route("/api/admin/broadcasts/test", methods=["POST"])
def admin_broadcast_test():
    """Пробная отправка только администраторам — посмотреть, как выглядит пост."""
    require_admin()
    bc = _bc_clean(request.get_json(force=True, silent=True) or {})
    if not ADMIN_CHAT_IDS:
        abort(400, description="ADMIN_CHAT_ID не задан — некому отправить пробное сообщение")
    sender = _BcSender(bc, telebot.TeleBot(BOT_TOKEN, threaded=False))
    ok = 0
    last_err = ""
    for tg_id in ADMIN_CHAT_IDS:
        try:
            sender.send(tg_id)
            ok += 1
        except Exception as e:
            last_err = str(e)
            log.warning("Пробная рассылка: %s: %s", tg_id, e)
    if not ok:
        abort(400, description=f"Не удалось отправить пробное сообщение. Откройте бота и нажмите /start. {last_err}"[:300])
    return jsonify({"ok": True, "sent": ok})


@app.route("/api/admin/broadcasts", methods=["POST"])
def admin_create_broadcast():
    require_admin()
    bc = _bc_clean(request.get_json(force=True, silent=True) or {})
    with _BC_LOCK:
        with DocSession() as db:
            if db.query(Broadcast).filter(Broadcast.status == "running").first():
                abort(409, description="Другая рассылка ещё идёт. Дождитесь окончания или остановите её.")
            _bl = blocked_ids(force=True)
            recipients = [t for (t,) in db.query(BotUser.telegram_id)
                          .filter(BotUser.is_blocked.is_(False)).order_by(BotUser.id).all()
                          if t not in _bl]
            if not recipients:
                abort(400, description="Пока некому отправлять: в базе нет ни одного пользователя бота")
            row = Broadcast(text=bc["text"], image=bc["image"] or None, button_mode=bc["button_mode"],
                            button_text=bc["button_text"] or None, button_url=bc["button_url"] or None,
                            status="running", total=len(recipients))
            db.add(row)
            db.commit()
            out = _bc_out(row)
    threading.Thread(target=_run_broadcast, args=(out["id"], bc, recipients), daemon=True,
                     name=f"broadcast-{out['id']}").start()
    return jsonify(out), 201


@app.route("/api/admin/broadcasts/<int:bid>/cancel", methods=["POST"])
def admin_cancel_broadcast(bid):
    require_admin()
    with DocSession() as db:
        row = db.get(Broadcast, bid)
        if row is None:
            abort(404, description="Рассылка не найдена")
        if row.status != "running":
            return jsonify(_bc_out(row))
    _BC_CANCEL.add(bid)
    return jsonify({"ok": True})



# =====================================================================
#  БРОШЕННЫЕ КОРЗИНЫ: мини-приложение присылает состав корзины, бот напоминает в личку
# =====================================================================

CART_REMINDERS_ON = (os.environ.get("CART_REMINDERS", "1").strip().lower() not in ("0", "false", "no", "off"))
try:
    CART_REMINDER_MINUTES = max(5, int(os.environ.get("CART_REMINDER_MINUTES", "30")))   # через сколько минут тишины напомнить
except ValueError:
    CART_REMINDER_MINUTES = 30
CART_REMINDER_MAX_AGE_H = 24        # старше суток корзину уже не трогаем
CART_REMINDER_COOLDOWN_H = 20       # одному человеку — не чаще раза за это время
CART_QUIET_FROM, CART_QUIET_TO = 22, 9   # ночью (по времени магазина) не беспокоим: напомним утром
CART_LOOP_SECONDS = 120


def _clean_cart_items(raw):
    if not isinstance(raw, list):
        abort(400, description="Некорректная корзина")
    out = []
    for it in raw[:30]:
        if not isinstance(it, dict):
            continue
        try:
            pid = int(it.get("id"))
            qty = int(it.get("qty"))
        except (TypeError, ValueError):
            continue
        if pid <= 0 or not (1 <= qty <= 99):
            continue
        out.append({"id": pid, "size": str(it.get("size") or "")[:64], "qty": qty})
    return out


@app.route("/api/cart", methods=["GET"])
def get_saved_cart():
    """Сохранённая корзина — мини-приложение восстанавливает её после повторного открытия."""
    user = require_tg_user()
    with DocSession() as db:
        row = db.query(AbandonedCart).filter(AbandonedCart.telegram_id == user["id"]).first()
        resp = jsonify({"items": list(row.items) if row else []})
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/cart", methods=["POST"])
def save_cart():
    user = require_tg_user()
    data = request.get_json(force=True, silent=True) or {}
    items = _clean_cart_items(data.get("items"))
    now = datetime.now(timezone.utc)
    with DocSession() as db:
        try:
            row = db.query(AbandonedCart).filter(AbandonedCart.telegram_id == user["id"]).first()
            if not items:
                if row is not None:
                    db.delete(row)
            elif row is None:
                db.add(AbandonedCart(telegram_id=user["id"], items=items, updated_at=now, reminded=False))
            elif row.items != items:                    # изменился состав — это новая активность
                row.items = items
                row.updated_at = now
                row.reminded = False
            db.commit()
        except IntegrityError:
            db.rollback()
        except Exception:
            db.rollback()
            log.exception("Не удалось сохранить корзину")
            return jsonify({"error": "Не удалось сохранить корзину"}), 500
    return jsonify({"ok": True})


def clear_saved_cart(tg_id):
    """Заказ оформлен — напоминать больше не о чем."""
    try:
        if not tg_id:
            return
        with DocSession() as db:
            db.query(AbandonedCart).filter(AbandonedCart.telegram_id == int(tg_id)).delete(synchronize_session=False)
            db.commit()
    except Exception:
        log.exception("Не удалось очистить сохранённую корзину")


def _cart_lines(items):
    """Актуальные позиции корзины по текущему каталогу: (строки текста, сумма). Нет в наличии/удалённые — пропускаем."""
    by_id = {p.get("id"): p for p in load_products()}
    lines, total = [], 0
    for it in items:
        p = by_id.get(it.get("id"))
        if not p:
            continue
        qty = int(it.get("qty") or 1)
        variants = p.get("variants") if isinstance(p.get("variants"), list) else None
        if variants:
            v = next((x for x in variants if x.get("name") == it.get("size")), None)
            if v is None:
                continue
            stock = v.get("stock")
        else:
            stock = p.get("stock")
        try:
            if stock is not None and stock != "":
                if int(stock) <= 0:
                    continue
                qty = min(qty, int(stock))
        except (TypeError, ValueError):
            pass
        try:
            price = int(float(p.get("price") or 0))
        except (TypeError, ValueError):
            price = 0
        label = p.get("name") or "Товар"
        if it.get("size"):
            label += f" ({it['size']})"
        lines.append((label, qty, price))
        total += price * qty
    return lines, total


def _cart_reminder_text(lines, total):
    import html as _html
    shown = lines[:5]
    rows = "\n".join(f"• {_html.escape(n)} × {q}" for n, q, _ in shown)
    if len(lines) > len(shown):
        rows += f"\n…и ещё {len(lines) - len(shown)}"
    return ("🛒 <b>Вы оставили товары в корзине</b>\n\n"
            f"{rows}\n\n"
            f"Сумма: <b>{fmt_price(total)}</b>\n\n"
            "Ваши товары ждут вас — хотите завершить заказ?")


def _in_quiet_hours():
    h = _shop_now().hour
    return h >= CART_QUIET_FROM or h < CART_QUIET_TO


def process_cart_reminders():
    """Один проход: находит корзины, к которым не прикасались ≥ CART_REMINDER_MINUTES, и шлёт одно напоминание."""
    if not CART_REMINDERS_ON or not BASE_URL or _in_quiet_hours():
        return 0
    now = datetime.now(timezone.utc)
    due_before = now - timedelta(minutes=CART_REMINDER_MINUTES)
    too_old = now - timedelta(hours=CART_REMINDER_MAX_AGE_H)
    cooldown = now - timedelta(hours=CART_REMINDER_COOLDOWN_H)
    with DocSession() as db:
        rows = [(r.id, r.telegram_id, list(r.items), r.last_reminded_at) for r in
                db.query(AbandonedCart).filter(AbandonedCart.reminded.is_(False),
                                               AbandonedCart.updated_at <= due_before,
                                               AbandonedCart.updated_at >= too_old).limit(200).all()]
    sent = 0
    for rid, tg_id, items, last_rem in rows:
        # «захватываем» строку: если параллельно уже обработали или человек изменил корзину — пропускаем
        with DocSession() as db:
            try:
                n = db.query(AbandonedCart).filter(AbandonedCart.id == rid, AbandonedCart.reminded.is_(False),
                                                   AbandonedCart.updated_at <= due_before).update(
                    {"reminded": True}, synchronize_session=False)
                db.commit()
            except Exception:
                db.rollback()
                continue
        if not n:
            continue
        try:
            lr = last_rem
            if lr is not None and lr.tzinfo is None:
                lr = lr.replace(tzinfo=timezone.utc)
            if lr is not None and lr > cooldown:
                continue                                   # недавно уже напоминали
            with DocSession() as db:
                blocked = db.query(BotUser.id).filter(BotUser.telegram_id == tg_id, BotUser.is_blocked.is_(True)).first()
            if blocked:
                continue
            lines, total = _cart_lines(items)
            if not lines:
                clear_saved_cart(tg_id)                   # всё разобрали или убрали из каталога
                continue
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton(text="🛒 Завершить заказ", web_app=types.WebAppInfo(url=BASE_URL + "/")))
            bot.send_message(tg_id, _cart_reminder_text(lines, total), parse_mode="HTML", reply_markup=kb)
            sent += 1
            with DocSession() as db:
                db.query(AbandonedCart).filter(AbandonedCart.id == rid).update(
                    {"last_reminded_at": datetime.now(timezone.utc)}, synchronize_session=False)
                db.commit()
            time.sleep(0.05)
        except telebot.apihelper.ApiTelegramException as e:
            kind, _w = _bc_classify(e)
            if kind == "blocked":
                _set_user_blocked(tg_id, True)
                clear_saved_cart(tg_id)
            else:
                log.warning("Напоминание о корзине для %s не отправлено: %s", tg_id, e)
        except Exception:
            log.exception("Напоминание о корзине для %s", tg_id)
    return sent


def _cart_reminder_loop():
    while True:
        time.sleep(CART_LOOP_SECONDS)
        try:
            process_cart_reminders()
        except Exception:
            log.exception("Цикл напоминаний о корзинах")


def start_cart_reminders():
    if not CART_REMINDERS_ON:
        log.info("Напоминания о брошенных корзинах выключены (CART_REMINDERS=0)")
        return
    threading.Thread(target=_cart_reminder_loop, daemon=True, name="cart-reminders").start()



# =====================================================================
#  «СООБЩИТЬ О ПОСТУПЛЕНИИ» и МИНИМАЛЬНАЯ СУММА ЗАКАЗА
# =====================================================================

def _stock_ok(stock):
    """Есть ли товар: учёт не ведётся (None) или остаток больше нуля."""
    if stock is None or stock == "":
        return True
    try:
        return int(stock) > 0
    except (TypeError, ValueError):
        return True


def _avail_map(products):
    """{(id товара, вкус или ""): есть ли в наличии}."""
    m = {}
    for p in products:
        pid = p.get("id")
        vs = p.get("variants")
        if isinstance(vs, list) and vs:
            for v in vs:
                m[(pid, v.get("name"))] = _stock_ok(v.get("stock"))
        else:
            m[(pid, "")] = _stock_ok(p.get("stock"))
    return m


def queue_restock_notifications(old_items, new_items):
    """Сравнивает каталог до и после сохранения; для позиций, у которых остаток стал >0, запускает рассылку подписчикам.
    Ловит все способы пополнить склад: правка товара, остаток по вкусам, возврат остатка при отмене заказа."""
    before, after = _avail_map(old_items), _avail_map(new_items)
    restocked = [k for k, ok in after.items() if ok and before.get(k) is False]
    if not restocked:
        return
    by_id = {p.get("id"): p for p in new_items}
    threading.Thread(target=_notify_restocked, args=(restocked, by_id), daemon=True, name="restock-notify").start()


def _variant_stock_of(p, size):
    vs = p.get("variants")
    if isinstance(vs, list) and vs:
        v = next((x for x in vs if x.get("name") == size), None)
        return v.get("stock") if v else None
    return p.get("stock")


def _restock_text(p, size):
    import html as _html
    name = _html.escape(p.get("name") or "Товар")
    if size:
        name += f" · {_html.escape(size)}"
    text = f"🔔 <b>Товар снова в наличии!</b>\n\n{name}"
    try:
        text += f"\nЦена: <b>{fmt_price(int(float(p.get('price') or 0)))}</b>"
    except (TypeError, ValueError):
        pass
    stock = _variant_stock_of(p, size)
    try:
        if stock is not None and stock != "" and int(stock) <= 10:
            text += f"\nОсталось: {int(stock)} шт. — успейте оформить заказ"
    except (TypeError, ValueError):
        pass
    return text


def _notify_restocked(keys, by_id):
    sender = telebot.TeleBot(BOT_TOKEN, threaded=False)
    for pid, size in keys:
        p = by_id.get(pid)
        if not p:
            continue
        try:
            with DocSession() as db:
                subs = [(s.id, s.telegram_id) for s in db.query(StockSubscription)
                        .filter(StockSubscription.product_id == pid, StockSubscription.size == (size or "")).all()]
        except Exception:
            log.exception("Не удалось прочитать подписки на поступление")
            continue
        if not subs:
            continue
        kb = None
        if BASE_URL:
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton(text="🛒 Открыть магазин", web_app=types.WebAppInfo(url=BASE_URL + "/")))
        text = _restock_text(p, size)
        for sub_id, tg_id in subs:
            for attempt in range(3):
                try:
                    sender.send_message(tg_id, text, parse_mode="HTML", reply_markup=kb)
                    break
                except telebot.apihelper.ApiTelegramException as e:
                    kind, wait = _bc_classify(e)
                    if kind == "retry" and attempt < 2:
                        time.sleep(wait)
                        continue
                    if kind == "blocked":
                        _set_user_blocked(tg_id, True)
                    else:
                        log.warning("Уведомление о поступлении для %s не отправлено: %s", tg_id, e)
                    break
                except Exception:
                    log.exception("Уведомление о поступлении для %s", tg_id)
                    break
            try:                                   # подписка одноразовая: после уведомления (или блокировки) удаляем
                with DocSession() as db:
                    db.query(StockSubscription).filter(StockSubscription.id == sub_id).delete(synchronize_session=False)
                    db.commit()
            except Exception:
                log.exception("Не удалось удалить подписку %s", sub_id)
            time.sleep(0.05)


def _clean_sub_target(data):
    """Проверяет product_id и вкус; возвращает (товар, канонический вкус или "")."""
    try:
        pid = int(data.get("product_id"))
    except (TypeError, ValueError):
        abort(400, description="Товар не найден")
    p = next((x for x in load_products() if x.get("id") == pid), None)
    if p is None:
        abort(404, description="Товар не найден")
    if p.get("variants"):
        v = find_variant(p, data.get("size"))
        if v is None:
            abort(400, description="Выберите вкус")
        return p, v["name"]
    return p, ""


@app.route("/api/stock-subscriptions", methods=["GET"])
def my_stock_subscriptions():
    user = require_tg_user()
    with DocSession() as db:
        rows = db.query(StockSubscription).filter(StockSubscription.telegram_id == user["id"]).all()
        resp = jsonify([{"product_id": r.product_id, "size": r.size} for r in rows])
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/stock-subscriptions", methods=["POST"])
def add_stock_subscription():
    user = require_tg_user()
    p, size = _clean_sub_target(request.get_json(force=True, silent=True) or {})
    if _avail_map([p]).get((p.get("id"), size)) is not False:
        abort(400, description="Этот товар уже в наличии — можно заказывать")
    with DocSession() as db:
        try:
            exists = db.query(StockSubscription).filter(
                StockSubscription.telegram_id == user["id"], StockSubscription.product_id == p["id"],
                StockSubscription.size == size).first()
            if exists is None:
                total = db.query(func.count(StockSubscription.id)).filter(
                    StockSubscription.telegram_id == user["id"]).scalar() or 0
                if total >= 50:
                    abort(400, description="Слишком много подписок — отмените ненужные")
                db.add(StockSubscription(telegram_id=user["id"], product_id=p["id"], size=size))
                db.commit()
        except IntegrityError:
            db.rollback()
    return jsonify({"ok": True, "product_id": p["id"], "size": size})


@app.route("/api/stock-subscriptions", methods=["DELETE"])
def remove_stock_subscription():
    user = require_tg_user()
    data = request.get_json(force=True, silent=True) or {}
    try:
        pid = int(data.get("product_id"))
    except (TypeError, ValueError):
        abort(400, description="Товар не найден")
    size = " ".join(str(data.get("size") or "").split())
    with DocSession() as db:
        q = db.query(StockSubscription).filter(StockSubscription.telegram_id == user["id"],
                                               StockSubscription.product_id == pid)
        # вкус сверяем без учёта регистра, как и при подписке
        for r in q.all():
            if r.size.casefold() == size.casefold():
                db.delete(r)
        db.commit()
    return jsonify({"ok": True})


# --- Минимальная сумма заказа (настраивается в админке) ----------------------

def get_min_order():
    """{"amount": рубли (0 — без ограничения), "pickup": действует ли и на самовывоз}."""
    try:
        with DocSession() as db:
            a, p = db.get(Meta, "min_order_amount"), db.get(Meta, "min_order_pickup")
            amount = int(a.value) if a is not None and str(a.value or "").strip().isdigit() else 0
            return {"amount": amount, "pickup": bool(p is not None and p.value == "1")}
    except Exception:
        log.exception("Не удалось прочитать минимальную сумму заказа")
        return {"amount": 0, "pickup": False}


def _set_meta(db, key, value):
    row = db.get(Meta, key)
    if row is None:
        db.add(Meta(key=key, value=value))
    else:
        row.value = value


@app.route("/api/admin/settings", methods=["GET"])
def admin_get_settings():
    require_admin()
    m = get_min_order()
    return jsonify({"min_order_amount": m["amount"], "min_order_pickup": m["pickup"]})


@app.route("/api/admin/settings", methods=["PUT"])
def admin_update_settings():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    raw = data.get("min_order_amount")
    try:
        amount = 0 if raw in (None, "") else int(float(raw))
    except (TypeError, ValueError):
        abort(400, description="Сумма должна быть числом")
    if amount < 0 or amount > 1_000_000:
        abort(400, description="Сумма должна быть от 0 до 1 000 000 ₽")
    pickup = bool(data.get("min_order_pickup"))
    with DocSession() as db:
        try:
            _set_meta(db, "min_order_amount", str(amount))
            _set_meta(db, "min_order_pickup", "1" if pickup else "0")
            db.commit()
        except Exception:
            db.rollback()
            log.exception("Не удалось сохранить настройки")
            return jsonify({"error": "Не удалось сохранить настройки"}), 500
    return jsonify({"min_order_amount": amount, "min_order_pickup": pickup})


# --- Telegram handlers -------------------------------------------------

@bot.message_handler(commands=["start"])
def cmd_start(message: types.Message):
    if message.chat.type == "private":
        register_bot_user(message.from_user)
    if not BASE_URL:
        bot.send_message(
            message.chat.id,
            "CLOUDS IN DEMU: мини-апп ещё не сконфигурирован (не задан WEBHOOK_URL)."
        )
        return

    keyboard = types.InlineKeyboardMarkup()
    keyboard.add(
        types.InlineKeyboardButton(
            text="🚀 Открыть CLOUDS IN DEMU",
            web_app=types.WebAppInfo(url=BASE_URL + "/")
        )
    )

    if SHOP_CONTACT:
        keyboard.add(
            types.InlineKeyboardButton(
                text="💬 Написать менеджеру",
                url=f"https://t.me/{SHOP_CONTACT}"
            )
        )

    link_row = []
    if CHANNEL_URL:
        link_row.append(types.InlineKeyboardButton(text="📢 Канал", url=CHANNEL_URL))
    if REVIEWS_URL:
        link_row.append(types.InlineKeyboardButton(text="⭐ Отзывы", url=REVIEWS_URL))
    if link_row:
        keyboard.row(*link_row)

    is_admin = bool(message.from_user) and message.from_user.id in ADMIN_CHAT_IDS
    if is_admin:
        keyboard.add(
            types.InlineKeyboardButton(
                text="Панель администратора",
                web_app=types.WebAppInfo(url=BASE_URL + "/admin")
            )
        )

    bot.send_message(
        message.chat.id,
        "☁️⚡ *CLOUDS IN DEMU*\n\n"
        "*Быть с лучшими — быть лучшим.*\n"
        "Бренды, которые ты знаешь — цены, которые не ожидал.\n\n"
        "🚀 Отправка по всей России в день оформления\n"
        "📍 Самовывоз — с ВМЗ\n"
        "🤝 Наилучшие условия сотрудничества\n\n"
        "По вопросам и консультациям — кнопка «Написать менеджеру».\n\n"
        "Нажмите кнопку ниже, чтобы открыть каталог и оформить заказ.",
        reply_markup=keyboard,
        parse_mode="Markdown",
    )



@bot.message_handler(func=lambda m: True, content_types=["text"])
def fallback(message: types.Message):
    cmd_start(message)


# --- Flask routes --------------------------------------------------------

@app.route("/", methods=["GET"])
def index():
    return serve_html("index.html")


@app.route("/api/config", methods=["GET"])
def public_config():
    return jsonify({"contact": SHOP_CONTACT, "channel_url": CHANNEL_URL, "reviews_url": REVIEWS_URL, "delivery_fee": DELIVERY_FEE,
                    "free_delivery_from": FREE_DELIVERY_FROM, "pickup_points": PICKUP_POINTS,
                    "cashback_percent": CASHBACK_PERCENT, "max_points_percent": MAX_POINTS_PERCENT,
                    "point_value": POINT_VALUE, "payment_info": payment_info(), "pvz_fee": PVZ_FEE,
                    "min_order": get_min_order()["amount"], "min_order_pickup": get_min_order()["pickup"]})


@app.route("/api/pvz/providers", methods=["GET"])
def pvz_providers():
    """Какие службы доставки с картой подключены (есть ключи API)."""
    conf = pvz.configured()
    out = []
    own = [x for x in load_pickup_points() if x.get("active", True)]
    if own:
        lats, lngs = [x["lat"] for x in own], [x["lng"] for x in own]
        out.append({"id": PVZ_OWN, "name": PVZ_OWN_NAME, "bounds": [min(lats), min(lngs), max(lats), max(lngs)]})
    out += [{"id": k, "name": v} for k, v in pvz.PROVIDERS.items() if conf.get(k)]
    resp = jsonify(out)
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/pvz", methods=["GET"])
def pvz_points():
    """Пункты выдачи в видимой области карты: ?provider=cdek|5post&s=&w=&n=&e="""
    provider = (request.args.get("provider") or "").strip()
    try:
        s, w, n, e = (float(request.args.get(k)) for k in ("s", "w", "n", "e"))
    except (TypeError, ValueError):
        return jsonify({"error": "Некорректная область карты", "points": []}), 400
    if provider == PVZ_OWN:
        pts = [[str(x["id"]), x["lat"], x["lng"], x.get("name") or "Пункт выдачи", x.get("address") or "",
                x.get("hours") or "", "pvz"]
               for x in load_pickup_points()
               if x.get("active", True) and s <= x["lat"] <= n and w <= x["lng"] <= e]
        return jsonify({"loading": False, "error": None, "total": len(pts), "points": pts})
    res = pvz.query(provider, s, w, n, e)
    resp = jsonify(res)
    resp.headers["Cache-Control"] = "no-store" if res.get("loading") or res.get("error") else "public, max-age=60"
    return resp


@app.route("/api/districts", methods=["GET"])
def public_districts():
    """Активные районы доставки с ценами (для выбора при оформлении заказа)."""
    items = [x for x in load_districts() if x.get("active", True)]
    resp = jsonify([{"id": x["id"], "name": x.get("name"), "fee": x.get("fee") or 0,
                     "payments": allowed_payments(x)} for x in items])
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/loyalty/balance", methods=["GET"])
def loyalty_balance():
    """Баланс баллов покупателя. Нет записи — создаём с балансом 0."""
    try:
        tg_id = int(request.args.get("telegram_id", ""))
        if tg_id <= 0:
            raise ValueError
    except (TypeError, ValueError):
        abort(400, description="Некорректный telegram_id")
    try:
        return jsonify(loyalty_get(tg_id))
    except Exception:
        log.exception("Не удалось получить баланс баллов")
        return jsonify({"error": "Не удалось получить баланс"}), 500


def parse_points(raw):
    """points_to_spend → целое число >= 0 (баллы списываются только целыми)."""
    if raw in (None, ""):
        return 0
    if isinstance(raw, bool):
        abort(400, description="Некорректное количество баллов")
    try:
        v = float(raw)
        if v < 0 or v != int(v):
            raise ValueError
    except (TypeError, ValueError, OverflowError):
        abort(400, description="Укажите количество баллов целым числом")
    return int(v)


def max_points_for(goods_total):
    """Максимум баллов к списанию: скидка в рублях (points * POINT_VALUE) не больше MAX_POINTS_PERCENT от суммы заказа."""
    return max(0, int(goods_total * MAX_POINTS_PERCENT / 100 / POINT_VALUE + 1e-9))


def cashback_points(paid_rub):
    """Кешбэк в баллах: round((сумма_рублями * 5%) / 0,5), округление «half up»."""
    return int(math.floor(paid_rub * CASHBACK_PERCENT / 100 / POINT_VALUE + 0.5 + 1e-9))


def order_loyalty_args(o):
    return (o.get("customer_chat_id"), int(o.get("points_spent") or 0),
            int(o.get("cashback") or 0), o.get("total") or 0)


@app.route("/products.json", methods=["GET"])
def products():
    # каталог берётся из базы; ответ держим в памяти 15 секунд (сбрасывается при любом изменении товаров),
    # чтобы не дёргать Neon на каждое открытие
    now = time.time()
    body = _PRODUCTS_CACHE["body"]
    if body is None or now - _PRODUCTS_CACHE["ts"] > 15:
        try:
            stats = rating_stats()
        except Exception:                          # сбой рейтингов не должен ломать каталог
            log.exception("Не удалось получить рейтинги товаров")
            stats = {}
        items = []
        for p in load_products():
            d = public_product(p)
            d["rating_avg"], d["rating_count"] = stats.get(p.get("id"), (0, 0))
            items.append(d)
        body = json.dumps(items, ensure_ascii=False).encode("utf-8")
        _PRODUCTS_CACHE["body"] = body
        _PRODUCTS_CACHE["ts"] = now
    resp = Response(body, mimetype="application/json")
    resp.headers["Cache-Control"] = "public, max-age=30"
    return resp


def parse_delivery(raw, pay_method=None):
    """Проверяет блок доставки из заказа и возвращает (delivery, error).
    pay_method — выбранный способ оплаты (transfer | cash); для района он должен быть разрешён."""
    raw = raw if isinstance(raw, dict) else {}
    mode = raw.get("mode")
    if mode not in ("pickup", "delivery", "pvz"):
        return None, "Выберите самовывоз или доставку"

    d = {"mode": mode, "point": None, "address": None, "asap": True, "date": None, "time": None, "fee": 0,
         "district_id": None, "district": None, "district_fee": None, "payment_method": None}
    if mode == "pickup":
        point = (raw.get("point") or "").strip()
        if point not in PICKUP_POINTS:
            return None, "Выберите пункт самовывоза"
        d["point"] = point
    elif mode == "pvz":
        provider = str(raw.get("provider") or "").strip()
        point_id = str(raw.get("point_id") or "").strip()[:64]
        if provider == PVZ_OWN:                     # свой пункт выдачи из админки: как самовывоз, без доплаты
            pt = next((x for x in load_pickup_points() if x.get("active", True) and str(x.get("id")) == point_id), None)
            if pt is None:
                return None, "Выбранный пункт выдачи недоступен — выберите другой"
            d["provider"], d["point_id"] = PVZ_OWN, point_id
            d["point"], d["address"], d["fee"] = pt.get("name"), pt.get("address"), 0
        else:
            if provider not in pvz.PROVIDERS or not pvz.configured().get(provider):
                return None, "Выберите службу доставки"
            if pay_method != PAY_TRANSFER:
                return None, "Для доставки в пункт выдачи доступна только оплата переводом"
            if not point_id:
                return None, "Выберите пункт выдачи на карте"
            known = pvz.find(provider, point_id)
            if known:                               # название и адрес берём из справочника, а не от клиента
                name, addr = known[3], known[4]
            elif pvz.cache_ready(provider):
                return None, "Выбранный пункт выдачи недоступен — выберите другой"
            else:                                   # справочник ещё грузится: принимаем данные клиента
                name = " ".join(str(raw.get("point") or "").split())[:160]
                addr = " ".join(str(raw.get("address") or "").split())[:300]
                if not name or not addr:
                    return None, "Выберите пункт выдачи на карте"
            d["provider"], d["point_id"] = provider, point_id
            d["point"], d["address"], d["fee"] = name, addr, PVZ_FEE
    else:
        address = (raw.get("address") or "").strip()
        if len(address) < 5:
            return None, "Укажите адрес доставки"
        d["address"] = address[:300]
        d["fee"] = DELIVERY_FEE
        # район и его цена берутся из базы (присланным клиентом ценам не верим)
        districts = [x for x in load_districts() if x.get("active", True)]
        if districts:
            try:
                did = int(raw.get("district_id"))
            except (TypeError, ValueError):
                return None, "Выберите район доставки"
            dist = next((x for x in districts if x.get("id") == did), None)
            if dist is None:
                return None, "Выбранный район недоступен — выберите другой"
            d["district_id"] = dist["id"]
            d["district"] = dist.get("name")
            d["district_fee"] = sanitize_fee(dist.get("fee")) or 0
            d["fee"] = d["district_fee"]
            # способ оплаты: только из разрешённых для района
            allowed = allowed_payments(dist)
            pm = METHOD_TO_DISTRICT_PAY.get(pay_method) or str(raw.get("payment_method") or "").strip()
            if not pm and len(allowed) == 1:
                pm = allowed[0]
            if not pm:
                return None, "Выберите способ оплаты"
            if pm not in allowed:
                return None, "Этот способ оплаты недоступен для выбранного района"
            d["payment_method"] = pm

    if not raw.get("asap", True):
        date_s = (raw.get("date") or "").strip()
        time_s = (raw.get("time") or "").strip()
        try:
            datetime.strptime(date_s, "%Y-%m-%d")
            datetime.strptime(time_s, "%H:%M")
        except ValueError:
            return None, "Укажите дату и время"
        d["asap"] = False
        d["date"] = date_s
        d["time"] = time_s
    return d, None


def delivery_text(d):
    if not isinstance(d, dict) or not d:
        return ""
    if d.get("mode") == "delivery":
        fee_txt = fmt_price(d["fee"]) if d.get("fee") else "бесплатно"
        line = (f"🚚 Доставка ({fee_txt}): "
                + (f"{d['district']}, " if d.get("district") else "") + f"{d.get('address') or '—'}")
    elif d.get("mode") == "pvz" and d.get("provider") == PVZ_OWN:
        line = f"📍 Пункт выдачи: {d.get('point') or '—'}\n{d.get('address') or '—'}"
    elif d.get("mode") == "pvz":
        fee_txt = fmt_price(d["fee"]) if d.get("fee") else "по тарифу перевозчика"
        line = (f"📦 {d.get('point') or 'Пункт выдачи ' + pvz.PROVIDERS.get(d.get('provider'), '')} ({fee_txt}):\n"
                f"{d.get('address') or '—'}\nID пункта: {d.get('point_id') or '—'}")
    else:
        line = f"📍 Самовывоз: {d.get('point') or '—'}"
    if d.get("asap", True):
        when = "⚡ Как можно скорее"
    else:
        try:
            day = datetime.strptime(d.get("date", ""), "%Y-%m-%d").strftime("%d.%m")
        except ValueError:
            day = d.get("date") or ""
        when = f"🕒 {day} в {d.get('time') or ''}"
    return line + "\n" + when


def payment_info():
    """Реквизиты для перевода (для мини-приложения и сообщений бота)."""
    return {"phone": PAY_PHONE, "bank": PAY_BANK, "alt": PAY_ALT, "manager": PAY_MANAGER}


def requisites_text(total):
    """Блок реквизитов и суммы к оплате для сообщения клиенту."""
    lines = ["💳 Оплата переводом по реквизитам", f"Сумма к оплате: {fmt_price(total)}"]
    if PAY_PHONE:
        lines.append(f"Номер: {PAY_PHONE}")
    if PAY_BANK:
        lines.append(f"Банк: {PAY_BANK}")
    if PAY_ALT:
        lines.append(f"Также доступен вариант: {PAY_ALT}")
    if PAY_MANAGER:
        lines.append(f"Менеджер: {PAY_MANAGER}")
    return "\n".join(lines)


def payment_line(o):
    p = order_payment(o)
    if not p:
        return ""
    line = f"💳 Оплата: {PAY_METHOD_LABELS[p['method']]}"
    if p["method"] == PAY_TRANSFER:
        line += f" — {PAY_STATUS_LABELS.get(p.get('status'), p.get('status'))}"
    return line


def order_text_blocks(o):
    """Общие куски текста заказа для сообщений клиенту и администратору (считаются по сохранённому заказу)."""
    delivery = o.get("delivery") or {}
    subtotal, discount = o.get("subtotal") or 0, o.get("discount") or 0
    discount_line = ""
    if discount > 0:
        discount_line = (f"Сумма товаров: {fmt_price(subtotal)}\n"
                         f"Промокод: {o.get('promo_code')} (−{fmt_price(discount)})\n")
    fee_line = ""
    if delivery.get("mode") == "delivery":
        fee_line = f"Доставка: {fmt_price(delivery['fee']) if delivery.get('fee') else 'бесплатно'}\n"
    elif delivery.get("mode") == "pvz" and delivery.get("provider") != PVZ_OWN:
        fee_line = f"Доставка в пункт выдачи: {fmt_price(delivery['fee']) if delivery.get('fee') else 'по тарифу перевозчика'}\n"
    spent, cb = int(o.get("points_spent") or 0), int(o.get("cashback") or 0)
    loyalty_line = (f"Оплачено баллами: {spent} б. ({fmt_price(o.get('points_discount') or 0)}) | "
                    f"Кешбэк после подтверждения: {cb} б. ({fmt_price(cb * POINT_VALUE)})\n")
    return {
        "items": "\n".join(order_item_line(i) for i in (o.get("items") or [])),
        "delivery": delivery_text(delivery),
        "discount": discount_line, "fee": fee_line, "loyalty": loyalty_line,
    }


def admin_order_text(o, header="🛒 Новый заказ"):
    """Текст заказа для администратора: клиент, состав, сумма, способ оплаты."""
    b = order_text_blocks(o)
    by_id = {p.get("id"): p for p in load_products()}

    def where(i):       # для менеджера — с категорией и серией, т.к. названия вкусов повторяются в разных линейках
        try:
            p = by_id.get(int(i.get("id")))
        except (TypeError, ValueError):
            p = None
        return " → ".join(x for x in (p.get("category"), p.get("subcategory")) if x) if p else ""

    items = "\n".join(order_item_line(i) + (f"\n   📁 {where(i)}" if where(i) else "")
                      for i in (o.get("items") or []))
    pay = payment_line(o)
    if is_transfer_order(o):
        tail = ("\nТовар спишется со склада только после нажатия «Принять заказ». "
                "Оплата автоматически не подтверждается — сверьте чек с поступлением денег.")
    else:
        tail = "\nТовар спишется со склада после нажатия «Принять»."
    return (
        f"{header} CD-{o.get('id')}\n\n"
        f"Клиент: {o.get('name')}\n"
        f"Телефон: {o.get('phone')}\n"
        + (f"Telegram: @{o['customer_username']}\n" if o.get("customer_username") else "")
        + f"\n{items}\n\n"
        f"{b['delivery']}\n"
        + (f"{pay}\n" if pay else "")
        + "\n"
        f"{b['discount']}{b['fee']}{b['loyalty']}"
        f"Итого: {fmt_price(o.get('total') or 0)}\n"
        + (f"\nКомментарий: {o['comment']}\n" if o.get("comment") else "")
        + tail
    )


def sniff_receipt(raw):
    """Тип файла определяем по содержимому, а не по имени и заголовкам клиента."""
    if raw[:3] == b"\xff\xd8\xff":
        return "image/jpeg", "jpg"
    if raw[:8] == b"\x89PNG\r\n\x1a\n":
        return "image/png", "png"
    if raw[:4] == b"RIFF" and raw[8:12] == b"WEBP":
        return "image/webp", "webp"
    if raw[:5] == b"%PDF-":
        return "application/pdf", "pdf"
    return None, None


def notify_admins_receipt(o, raw, ctype, fname):
    """Администратору: сначала чек (фото/файл), затем заказ с кнопками. Решение принимает только администратор."""
    oid = o.get("id")
    if not ADMIN_CHAT_IDS:
        log.warning("ADMIN_CHAT_ID не задан — некому отправить чек по заказу CD-%s", oid)
    for admin_id in ADMIN_CHAT_IDS:
        sent = False
        caption = f"🧾 Чек к заказу CD-{oid} · {fmt_price(o.get('total') or 0)}"
        try:
            if ctype in ("image/jpeg", "image/png"):
                try:
                    f = io.BytesIO(raw)
                    f.name = fname
                    bot.send_photo(admin_id, f, caption=caption)
                    sent = True
                except Exception as e:
                    log.warning("Фото чека не ушло как фото (%s), отправляю файлом", e)
            if not sent:
                f = io.BytesIO(raw)
                f.name = fname
                bot.send_document(admin_id, f, caption=caption, visible_file_name=fname)
                sent = True
        except Exception as e:
            log.warning("Не удалось переслать чек администратору %s: %s", admin_id, e)
        text = admin_order_text(o, "💳 Заказ с оплатой переводом")
        if not sent:
            text += "\n\n⚠️ Чек не удалось переслать в Telegram — откройте его в админ-панели (вкладка «Заказы»)."
        try:
            bot.send_message(admin_id, text, reply_markup=order_keyboard(oid, transfer=True,
                                                                        customer_chat_id=o.get("customer_chat_id")))
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)


def attach_receipt(oid, raw, uploaded_by, source):
    """Сохраняет чек в базе, переводит оплату в «Чек получен, ожидает проверки» и отправляет заказ
    администратору. Оплата НЕ подтверждается — это решает администратор кнопкой.
    Возвращает (заказ, None) либо (None, текст_ошибки)."""
    if not raw:
        return None, "Файл пустой"
    if len(raw) > RECEIPT_MAX_BYTES:
        return None, f"Файл слишком большой (до {RECEIPT_MAX_BYTES // (1024 * 1024)} МБ)"
    ctype, ext = sniff_receipt(raw)
    if not ctype:
        return None, "Поддерживаются фото (JPG, PNG, WEBP) и PDF"
    with DATA_LOCK:
        orders = load_orders()
        o = next((x for x in orders if x.get("id") == oid), None)
        if o is None:
            return None, "Заказ не найден"
        p = order_payment(o)
        if not p or p["method"] != PAY_TRANSFER:
            return None, "Для этого заказа чек не нужен"
        if o.get("status") not in PENDING_STATUSES:
            return None, "Заказ уже обработан — чек не нужен"
        if p.get("status") != "awaiting_receipt":
            return None, "Чек по этому заказу уже отправлен — ждите подтверждения менеджера"
        fname = f"receipt-CD{oid}.{ext}"
        with DocSession() as db:
            try:
                rec = PaymentReceipt(order_id=oid, filename=fname, content_type=ctype, size=len(raw),
                                     data=raw, uploaded_by=uploaded_by)
                db.add(rec)
                db.commit()
                rid = rec.id
            except Exception:
                db.rollback()
                raise
        p["receipt_id"], p["receipt_name"], p["receipt_at"], p["receipt_source"] = rid, fname, _now_iso(), source
        set_pay_status(o, "pending", source)
        o["admin_notified"] = True
        save_orders(orders)
    notify_admins_receipt(o, raw, ctype, fname)
    return o, None


def _is_order_owner(o):
    """Владелец заказа: либо одноразовый токен из ответа на оформление, либо подписанный initData Telegram."""
    token = request.form.get("token") or request.headers.get("X-Order-Token") or ""
    if token and o.get("receipt_token") and hmac.compare_digest(str(token), str(o["receipt_token"])):
        return True
    user = verify_telegram_init_data(request.headers.get("X-Telegram-Init-Data", ""))
    return bool(user and o.get("customer_chat_id") and user["id"] == o["customer_chat_id"])


@app.route("/api/orders/<int:oid>/receipt", methods=["POST"])
def upload_receipt(oid):
    """Клиент прикрепляет фото/файл чека к заказу с оплатой переводом (multipart: file, token)."""
    order = next((o for o in load_orders() if o.get("id") == oid), None)
    if order is None:
        abort(404, description="Заказ не найден")
    if not _is_order_owner(order):
        abort(403, description="Не удалось подтвердить, что это ваш заказ. "
                               "Закройте магазин и откройте его заново из Telegram.")
    f = request.files.get("file")
    if f is None:
        abort(400, description="Прикрепите фото или файл чека")
    updated, err = attach_receipt(oid, f.read(RECEIPT_MAX_BYTES + 1), order.get("customer_chat_id"), "app")
    if err:
        abort(400, description=err)
    if updated.get("customer_chat_id"):
        try:
            bot.send_message(updated["customer_chat_id"],
                             f"🧾 Чек по заказу CD-{oid} получен и передан менеджеру на проверку.\n"
                             "Как только оплата будет подтверждена, мы сообщим вам в этом чате.")
        except Exception as e:
            log.warning("Не удалось подтвердить клиенту получение чека: %s", e)
    return jsonify(public_order(updated))


@app.route("/api/admin/orders/<int:oid>/receipt", methods=["GET"])
def admin_get_receipt(oid):
    """Чек заказа для администратора (только с паролем админки; публично чеки не отдаются)."""
    require_admin()
    with DocSession() as db:
        rec = (db.query(PaymentReceipt).filter(PaymentReceipt.order_id == oid)
               .order_by(PaymentReceipt.id.desc()).first())
        if rec is None:
            abort(404, description="Чек не найден")
        data, ctype, fname = rec.data, rec.content_type, rec.filename
    resp = Response(data, mimetype=ctype)
    resp.headers["Content-Disposition"] = f'inline; filename="{fname}"'
    resp.headers["Cache-Control"] = "private, no-store"
    resp.headers["X-Content-Type-Options"] = "nosniff"
    return resp


_CD_RE = re.compile(r"(?:CD-?)?(\d{1,9})", re.IGNORECASE)


@bot.message_handler(content_types=["photo", "document"])
def on_receipt_in_chat(message: types.Message):
    """Чек, присланный боту в чат (фото или файл): прикрепляется к заказу клиента, ожидающему чек."""
    uid = message.from_user.id if message.from_user else None
    if not uid:
        return
    with DATA_LOCK:
        waiting = [o for o in load_orders()
                   if o.get("customer_chat_id") == uid and is_transfer_order(o)
                   and o.get("status") in PENDING_STATUSES
                   and order_payment(o).get("status") == "awaiting_receipt"]
    if not waiting:
        bot.send_message(message.chat.id, "Сейчас нет заказов, которые ждут чек. "
                                          "Оформите заказ в магазине и выберите оплату переводом по реквизитам.")
        return
    target = None
    m = _CD_RE.search(message.caption or "")
    if m:
        target = next((o for o in waiting if o.get("id") == int(m.group(1))), None)
    if target is None and len(waiting) == 1:
        target = waiting[0]
    if target is None:
        ids = ", ".join(f"CD-{o['id']}" for o in sorted(waiting, key=lambda x: x["id"]))
        bot.send_message(message.chat.id, f"Ждут чек несколько заказов: {ids}.\n"
                                          "Отправьте файл ещё раз и укажите номер заказа в подписи, например CD-"
                                          f"{waiting[0]['id']}.")
        return
    if message.photo:
        f_id, f_size = message.photo[-1].file_id, message.photo[-1].file_size
    else:
        f_id, f_size = message.document.file_id, message.document.file_size
    if f_size and f_size > RECEIPT_MAX_BYTES:
        bot.send_message(message.chat.id, f"Файл слишком большой (до {RECEIPT_MAX_BYTES // (1024 * 1024)} МБ).")
        return
    try:
        raw = bot.download_file(bot.get_file(f_id).file_path)
    except Exception as e:
        log.warning("Не удалось скачать чек из Telegram: %s", e)
        bot.send_message(message.chat.id, "Не удалось получить файл. Попробуйте отправить чек ещё раз.")
        return
    updated, err = attach_receipt(target["id"], raw, uid, "bot")
    if err:
        bot.send_message(message.chat.id, err)
        return
    bot.send_message(message.chat.id,
                     f"🧾 Чек по заказу CD-{updated['id']} получен и передан менеджеру на проверку.\n"
                     "Как только оплата будет подтверждена, мы сообщим вам в этом чате.")


@app.route("/api/order", methods=["POST"])
@app.route("/api/orders", methods=["POST"])
@locked
def create_order():
    data = request.get_json(force=True, silent=True) or {}

    name = (data.get("name") or "").strip()
    phone = (data.get("phone") or "").strip()
    comment = (data.get("comment") or "").strip()
    items = data.get("items") or []

    if not name or not phone:
        abort(400, description="Укажите имя и телефон")
    if not isinstance(items, list) or not items:
        abort(400, description="Корзина пуста")
    for it in items:
        try:
            if not isinstance(it, dict) or int(it.get("qty") or 1) < 1:
                raise ValueError
        except (TypeError, ValueError):
            abort(400, description="Некорректное количество товара")

    # способ оплаты: transfer (перевод по реквизитам) или cash (наличные при встрече)
    raw_delivery = data.get("delivery") if isinstance(data.get("delivery"), dict) else {}
    pay_method = str(data.get("pay_method") or "").strip()
    if pay_method not in PAY_METHOD_LABELS:       # клиент старой версии: берём из настройки района
        pay_method = DISTRICT_PAY_TO_METHOD.get(str(raw_delivery.get("payment_method") or "").strip(), "")
    if pay_method not in PAY_METHOD_LABELS:
        abort(400, description="Выберите способ оплаты")
    is_transfer = pay_method == PAY_TRANSFER

    delivery, delivery_err = parse_delivery(data.get("delivery"), pay_method)
    if delivery_err:
        abort(400, description=delivery_err)

    # цены берём из базы, а не из запроса: итог заказа считается только на сервере
    _products_by_id = {p.get("id"): p for p in load_products()}
    for it in items:
        try:
            _p = _products_by_id.get(int(it.get("id")))
        except (TypeError, ValueError):
            _p = None
        if _p is None:
            abort(400, description=f"Товар «{it.get('name') or '—'}» больше не продаётся — обновите каталог")
        it["price"] = int(_p.get("price") or 0)
        if _p.get("variants"):                              # товар со вкусами: вкус обязателен и должен существовать
            _v = find_variant(_p, it.get("size"))
            if _v is None:
                _sz = " ".join(str(it.get("size") or "").split())
                abort(400, description=(f"«{_p.get('name')}»: вкуса «{_sz}» больше нет — обновите каталог" if _sz
                                        else f"«{_p.get('name')}»: выберите вкус"))
            it["size"] = _v["name"]
            it["flavor"] = _v["name"]

    subtotal = sum(int(i.get("price") or 0) * int(i.get("qty") or 1) for i in items)

    tg_user = data.get("tg_user") or {}
    try:
        customer_chat_id = int(tg_user.get("id")) if tg_user.get("id") else None
    except (TypeError, ValueError):
        customer_chat_id = None
    customer_username = (tg_user.get("username") or "").strip() or None

    promo_code_raw = (data.get("promo_code") or "").strip()
    promo = None
    discount = 0
    if promo_code_raw:
        promo = find_promo_by_code(promo_code_raw)
        promo_err = validate_promo_for_use(promo, subtotal, customer_chat_id)
        if promo_err:
            abort(400, description=promo_err)
        discount = compute_promo_discount(promo, subtotal)

    # --- баллы: проверяем до любых списаний ---
    goods_total = subtotal - discount                       # сумма корзины с учётом промокода
    if delivery["mode"] == "delivery":
        delivery["fee"] = delivery_fee_for(goods_total, delivery.get("district_fee"))   # цена района; бесплатно от FREE_DELIVERY_FROM
    _mo = get_min_order()
    if _mo["amount"] > 0 and goods_total < _mo["amount"] and (delivery["mode"] == "delivery" or (delivery["mode"] == "pvz" and delivery.get("provider") != PVZ_OWN) or _mo["pickup"]):
        abort(400, description=(f"Минимальная сумма заказа{' на доставку' if not _mo['pickup'] else ''} — {fmt_price(_mo['amount'])}. "
                                f"Добавьте товаров ещё на {fmt_price(_mo['amount'] - goods_total)}"))
    points_to_spend = parse_points(data.get("points_to_spend"))
    if points_to_spend:
        if not customer_chat_id:
            abort(400, description="Оплата баллами доступна только при заказе из Telegram")
        try:
            balance = loyalty_get(customer_chat_id)["points_balance"]
        except Exception:
            log.exception("Не удалось прочитать баланс баллов")
            return jsonify({"error": "Не удалось проверить баланс баллов"}), 500
        if points_to_spend > balance:
            abort(400, description=f"Недостаточно баллов: на балансе {balance}")
        max_points = max_points_for(goods_total)
        if points_to_spend > max_points:
            abort(400, description=f"Баллами можно оплатить не больше {MAX_POINTS_PERCENT:g}% суммы заказа "
                                   f"(до {max_points} баллов)")

    points_discount = round(points_to_spend * POINT_VALUE, 2)      # скидка в рублях = баллы * 0,5
    total = round(goods_total - points_discount + delivery["fee"], 2)   # к оплате рублями
    cashback = cashback_points(total) if customer_chat_id else 0       # баллы за оплаченные рубли

    # остатки только проверяем: списание — после того, как админ нажмёт «Принять»
    stock_err = check_stock(items)
    if stock_err:
        abort(400, description=stock_err)

    new_balance = None
    if customer_chat_id:
        try:
            # баллы к оплате резервируем сразу, кешбэк начислится при принятии заказа
            new_balance = loyalty_apply(customer_chat_id, points_to_spend, 0, 0, "Оплата баллами нового заказа")
        except ValueError:
            abort(400, description="Недостаточно баллов на балансе")
        except Exception:
            log.exception("Не удалось обновить баланс баллов")
            return jsonify({"error": "Не удалось списать баллы, попробуйте ещё раз"}), 500

    # снимок закупочной цены на момент заказа (для расчёта прибыли; клиентские значения игнорируем)
    _cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in load_products()}
    for it in items:
        try:
            it["cost_price"] = _cost_by_id.get(int(it.get("id")))
        except (TypeError, ValueError):
            it["cost_price"] = None

    orders = load_orders()
    new_id = (max([o.get("id", 0) for o in orders], default=0) + 1)
    created_iso = datetime.now(timezone.utc).isoformat()
    pay_status = "awaiting_receipt" if is_transfer else "cash"
    order = {
        "id": new_id,
        "created_at": created_iso,
        "name": name,
        "phone": phone,
        "comment": comment,
        "items": items,
        "subtotal": subtotal,
        "discount": discount,
        "promo_code": promo.get("code") if promo else None,
        "delivery": delivery,
        "payment_method": delivery.get("payment_method"),
        "total": total,
        "customer_chat_id": customer_chat_id,
        "customer_username": customer_username,
        "status": "new",
        "status_history": [{"status": "new", "at": datetime.now(timezone.utc).isoformat(), "by": "customer"}],
        "stock_deducted": False,
        "cashback_credited": False,
        "goods_total": goods_total,
        "points_spent": points_to_spend,
        "points_discount": points_discount,
        "cashback": cashback,
        "loyalty_applied": bool(customer_chat_id),
        "messages": [],
        # оплата: способ, статус, время изменения статуса и ссылка на чек (сам чек — в таблице payment_receipts)
        "payment": {
            "method": pay_method, "status": pay_status, "status_changed_at": created_iso,
            "history": [{"status": pay_status, "at": created_iso, "by": "customer"}],
            "receipt_id": None, "receipt_name": None, "receipt_at": None,
        },
        # по переводу администратор узнаёт о заказе только после получения чека
        "admin_notified": not is_transfer,
    }
    if is_transfer:
        order["receipt_token"] = uuid.uuid4().hex      # нужен, чтобы прикрепить чек к этому заказу
    orders.append(order)
    save_orders(orders)
    clear_saved_cart(customer_chat_id)

    if promo:
        promos = load_promos()
        for p in promos:
            if p.get("id") == promo.get("id"):
                p["used_count"] = int(p.get("used_count") or 0) + 1
        save_promos(promos)

    blocks = order_text_blocks(order)
    pay_line = payment_line(order)

    if customer_chat_id:
        head = ("✅ Заказ оформлен!\n\n" if not is_transfer else "✅ Заказ создан, осталось оплатить!\n\n")
        body = (f"{head}"
                f"Номер заказа: CD-{new_id}\n"
                f"{blocks['items']}\n\n"
                f"{blocks['delivery']}\n"
                f"{pay_line}\n\n"
                f"{blocks['discount']}{blocks['fee']}{blocks['loyalty']}"
                f"Итого: {fmt_price(total)}\n\n")
        if is_transfer:
            body += (requisites_text(total) + "\n\n"
                     "📎 Отправьте чек (фото или файл) прямо в этот чат — можно подписать номером заказа — "
                     "или прикрепите его в магазине: Профиль → заказ. "
                     "Менеджер проверит оплату и подтвердит заказ. Автоматически оплата не подтверждается.")
        else:
            body += "Оплата наличными при встрече. Заказ в обработке — как только менеджер его примет, мы сообщим вам в этом чате."
        try:
            bot.send_message(customer_chat_id, body)
        except Exception as e:
            log.warning("Не удалось отправить подтверждение покупателю: %s", e)

    if not is_transfer:
        # наличные: заказ сразу уходит администратору с кнопками «Принять / Отклонить»
        kb = order_keyboard(new_id, customer_chat_id=customer_chat_id)
        admin_text = admin_order_text(order)
        for admin_id in ADMIN_CHAT_IDS:
            try:
                bot.send_message(admin_id, admin_text, reply_markup=kb)
            except Exception as e:
                log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)
    # перевод: администратору заказ и чек уйдут, когда клиент пришлёт чек (attach_receipt)

    return jsonify({"ok": True, "order_id": new_id, "total": total, "points_spent": points_to_spend,
                    "points_discount": points_discount, "cashback": cashback, "points_balance": new_balance,
                    "delivery_fee": delivery["fee"], "district": delivery.get("district"),
                    "payment_method": delivery.get("payment_method"),
                    "pay_method": pay_method, "pay_status": pay_status,
                    "receipt_token": order.get("receipt_token"),
                    "payment_info": payment_info() if is_transfer else None}), 201


@app.route("/api/promo/check", methods=["POST"])
def check_promo():
    """Проверка промокода из корзины (до оформления заказа)."""
    data = request.get_json(force=True, silent=True) or {}
    code = (data.get("code") or "").strip()
    try:
        subtotal = int(float(data.get("subtotal") or 0))
    except (TypeError, ValueError):
        subtotal = 0
    tg_user = data.get("tg_user") or {}
    try:
        customer_chat_id = int(tg_user.get("id")) if tg_user.get("id") else None
    except (TypeError, ValueError):
        customer_chat_id = None
    if not code:
        abort(400, description="Введите промокод")

    promo = find_promo_by_code(code)
    err = validate_promo_for_use(promo, subtotal, customer_chat_id)
    if err:
        abort(400, description=err)

    discount = compute_promo_discount(promo, subtotal)
    return jsonify({
        "ok": True,
        "code": promo.get("code"),
        "type": promo.get("type"),
        "value": promo.get("value"),
        "discount": discount,
        "new_total": subtotal - discount,
    })


@app.route("/api/orders", methods=["GET"])
def customer_orders():
    """История заказов покупателя (по его Telegram ID)."""
    try:
        tg_id = int(request.args.get("tg_id", ""))
    except (TypeError, ValueError):
        abort(400, description="Некорректный tg_id")
    orders = load_orders()
    mine = [o for o in orders if o.get("customer_chat_id") == tg_id]
    mine.sort(key=lambda o: o.get("id", 0), reverse=True)
    return jsonify([public_order(o) for o in mine])


@app.route("/api/orders/<int:oid>/cancel", methods=["POST"])
@locked
def customer_cancel_order(oid):
    """Покупатель отменяет свой заказ, если он ещё не взят в обработку."""
    data = request.get_json(force=True, silent=True) or {}
    try:
        tg_id = int(data.get("tg_id"))
    except (TypeError, ValueError):
        abort(400, description="Некорректный tg_id")

    orders = load_orders()
    order = next((o for o in orders if o.get("id") == oid), None)
    if not order:
        abort(404, description="Заказ не найден")
    if order.get("customer_chat_id") != tg_id:
        abort(403, description="Это не ваш заказ")
    if order.get("status") != "new":
        abort(400, description="Заказ уже обработан — отмена недоступна")

    err, _changed = set_order_status(order, "cancelled", "customer")   # вернёт баллы, товар на склад (если был списан)
    if err:
        abort(400, description=err)
    save_orders(orders)
    notify_customer_status(order)

    for admin_id in (ADMIN_CHAT_IDS if order.get("admin_notified", True) else ()):
        try:
            bot.send_message(admin_id, f"❌ Клиент отменил заказ CD-{oid}")
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)

    return jsonify(public_order(order))


@app.route("/api/question", methods=["POST"])
@locked
def create_question():
    data = request.get_json(force=True, silent=True) or {}

    question = (data.get("question") or "").strip()
    product_name = (data.get("product_name") or "").strip()
    try:
        product_id = int(data.get("product_id"))
    except (TypeError, ValueError):
        product_id = None

    if not question:
        abort(400, description="Введите вопрос")

    tg_user = data.get("tg_user") or {}
    try:
        customer_chat_id = int(tg_user.get("id")) if tg_user.get("id") else None
    except (TypeError, ValueError):
        customer_chat_id = None
    customer_username = (tg_user.get("username") or "").strip() or None

    questions = load_questions()
    new_id = (max([q.get("id", 0) for q in questions], default=0) + 1)
    entry = {
        "id": new_id,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "product_id": product_id,
        "product_name": product_name,
        "question": question,
        "customer_chat_id": customer_chat_id,
        "customer_username": customer_username,
        "status": "new",
        "messages": [],
    }
    questions.append(entry)
    save_questions(questions)

    if customer_chat_id:
        try:
            bot.send_message(
                customer_chat_id,
                "✅ Ваш вопрос отправлен администратору.\n\n"
                f"Товар: {product_name}\n"
                f"Вопрос: {question}\n\n"
                "Мы ответим вам в этом чате."
            )
        except Exception as e:
            log.warning("Не удалось отправить подтверждение по вопросу: %s", e)

    admin_text = (
        f"❓ Новый вопрос по товару «{product_name}»\n\n"
        + (f"От: @{customer_username}\n\n" if customer_username else "\n")
        + f"{question}\n\n"
        "Откройте панель администратора (вкладка «Вопросы»), чтобы ответить клиенту."
    )
    for admin_id in ADMIN_CHAT_IDS:
        try:
            bot.send_message(admin_id, admin_text)
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)

    return jsonify({"ok": True, "question_id": new_id}), 201


_THUMB_CACHE = OrderedDict()
_THUMB_MAX = 400                      # превью держим в памяти (по ~15–40 КБ), старые вытесняются
_THUMB_WIDTHS = (240, 480, 800)


def make_thumb(data, width):
    """Уменьшенная копия фото (WebP). None — если уменьшать нельзя (gif/анимация/нет Pillow)."""
    if Image is None:
        return None
    try:
        img = Image.open(io.BytesIO(data))
        if getattr(img, "n_frames", 1) > 1 or img.width <= width:
            return None
        img.thumbnail((width, width * 4))
        if img.mode not in ("RGB", "RGBA"):
            img = img.convert("RGBA" if "transparency" in img.info or img.mode in ("P", "LA") else "RGB")
        buf = io.BytesIO()
        img.save(buf, "WEBP", quality=80, method=4)
        return buf.getvalue()
    except Exception:
        return None


@app.route("/uploads/<path:filename>", methods=["GET"])
def uploaded_file(filename):
    # фото лежат в базе; имена — uuid, содержимое не меняется, кэшируем надолго
    # ?w=240|480|800 — уменьшенная копия для карточек каталога (в разы легче оригинала)
    w = request.args.get("w", type=int)
    if w not in _THUMB_WIDTHS:
        w = None
    key = (filename, w)
    if w and key in _THUMB_CACHE:
        _THUMB_CACHE.move_to_end(key)
        body, mime = _THUMB_CACHE[key]
    else:
        with DocSession() as db:
            img = db.get(StoredImage, filename)
            if img is None:
                abort(404)
            body, mime = img.data, img.content_type
        if w:
            thumb = make_thumb(body, w)
            if thumb is not None:
                body, mime = thumb, "image/webp"
            _THUMB_CACHE[key] = (body, mime)
            while len(_THUMB_CACHE) > _THUMB_MAX:
                _THUMB_CACHE.popitem(last=False)
    resp = Response(body, mimetype=mime)
    resp.headers["Cache-Control"] = "public, max-age=2592000, immutable"
    resp.set_etag(f"{filename}-{w}" if w else filename)
    return resp.make_conditional(request)


@app.route("/admin", methods=["GET"])
def admin_page():
    return serve_html("admin.html")


@app.route("/brand/<path:filename>", methods=["GET"])
def brand_file(filename):
    resp = send_from_directory(os.path.join(APP_DIR, "brand"), filename)
    resp.headers["Cache-Control"] = "public, max-age=86400"
    return resp


@app.route("/healthz", methods=["GET"])
def healthz():
    return {"status": "ok"}


# --- Admin API -------------------------------------------------------

@app.route("/api/admin/login", methods=["POST"])
def admin_login():
    require_admin()
    return jsonify({"ok": True})


@app.route("/api/admin/products", methods=["GET"])
def admin_get_products():
    require_admin()
    return jsonify([admin_product(p) for p in load_products()])


@app.route("/api/admin/products", methods=["POST"])
@locked
def admin_create_product():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_products()
    new_id = (max([p.get("id", 0) for p in items], default=0) + 1)
    sizes_raw = data.get("sizes", "")
    sizes = [s.strip() for s in sizes_raw.split(",") if s.strip()] if isinstance(sizes_raw, str) else (sizes_raw or [])
    try:
        price = int(float(data.get("price") or 0))
    except (TypeError, ValueError):
        price = 0
    images = sanitize_images(data.get("images") if "images" in data else data.get("image"))
    product = {
        "id": new_id,
        "name": (data.get("name") or "").strip(),
        "category": canonical_category(data.get("category")),
        "subcategory": _clean_name(data.get("subcategory")),
        "price": price,
        "old_price": sanitize_old_price(data.get("old_price")),
        "badge": sanitize_badge(data.get("badge")),
        "sizes": sizes or ["Стандарт"],
        "swatch": int(data.get("swatch") or 0) % 6,
        "desc": (data.get("desc") or "").strip(),
        "images": images,
        "image": images[0] if images else None,
        "stock": sanitize_stock(data.get("stock")),
        "cost_price": sanitize_cost_price(data.get("cost_price")),
    }
    _variants = sanitize_variants(data.get("variants"))
    if _variants:                                           # учёт остатков по вкусам
        product["variants"] = _variants
        sync_variant_fields(product)
    items.append(product)
    save_products(items)
    return jsonify(admin_product(product)), 201


@app.route("/api/admin/products/<int:pid>", methods=["PUT"])
@locked
def admin_update_product(pid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_products()
    for p in items:
        if p.get("id") == pid:
            if "name" in data:
                p["name"] = (data.get("name") or "").strip()
            if "category" in data:
                p["category"] = canonical_category(data.get("category"), current=p.get("category"))
            if "subcategory" in data:
                p["subcategory"] = _clean_name(data.get("subcategory"))
            if "price" in data:
                try:
                    p["price"] = int(float(data.get("price") or 0))
                except (TypeError, ValueError):
                    pass
            if "old_price" in data:
                p["old_price"] = sanitize_old_price(data.get("old_price"))
            if "cost_price" in data:
                p["cost_price"] = sanitize_cost_price(data.get("cost_price"))
            if "badge" in data:
                p["badge"] = sanitize_badge(data.get("badge"))
            if "variants" in data:
                _variants = sanitize_variants(data.get("variants"))
                if _variants:
                    p["variants"] = _variants
                    sync_variant_fields(p)
                else:
                    p.pop("variants", None)                 # вернуться к общему остатку без вкусов
            if "sizes" in data and not p.get("variants"):
                sizes_raw = data.get("sizes", "")
                p["sizes"] = [s.strip() for s in sizes_raw.split(",") if s.strip()] if isinstance(sizes_raw, str) else (sizes_raw or p["sizes"])
            if "stock" in data and not p.get("variants"):
                p["stock"] = sanitize_stock(data.get("stock"))
            elif "stock" in data and "variants" not in data:
                abort(400, description="Остаток этого товара задаётся по вкусам")
            if "desc" in data:
                p["desc"] = (data.get("desc") or "").strip()
            if "swatch" in data:
                p["swatch"] = int(data.get("swatch") or 0) % 6
            old_imgs = list(p.get("images") or [])
            if "images" in data:
                images = sanitize_images(data.get("images"))
                p["images"] = images
                p["image"] = images[0] if images else None
            elif "image" in data:
                images = sanitize_images(data.get("image"))
                p["images"] = images
                p["image"] = images[0] if images else None
            save_products(items)
            purge_unused_images(set(old_imgs) - set(p.get("images") or []))
            return jsonify(admin_product(p))
    abort(404, description="Товар не найден")


@app.route("/api/admin/products/<int:pid>/variant-stock", methods=["PUT"])
@locked
def admin_set_variant_stock(pid):
    """Меняет остаток одного вкуса: {"name": "Манго", "stock": 10} или {"name": "Манго", "delta": -1}."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    name = " ".join(str(data.get("name") or "").split())
    if not name:
        abort(400, description="Не указан вкус")
    items = load_products()
    for p in items:
        if p.get("id") != pid:
            continue
        v = find_variant(p, name) if p.get("variants") else None
        if v is None:
            abort(404, description="Вкус не найден")
        if "delta" in data:
            try:
                delta = int(data.get("delta"))
            except (TypeError, ValueError):
                abort(400, description="Некорректное изменение остатка")
            cur = int(v["stock"]) if v.get("stock") is not None else 0
            v["stock"] = max(0, min(1_000_000, cur + delta))
        else:
            v["stock"] = sanitize_stock(data.get("stock"))
        sync_variant_fields(p)
        save_products(items)
        return jsonify(admin_product(p))
    abort(404, description="Товар не найден")


@app.route("/api/admin/products/<int:pid>", methods=["DELETE"])
@locked
def admin_delete_product(pid):
    require_admin()
    items = load_products()
    new_items = [p for p in items if p.get("id") != pid]
    if len(new_items) == len(items):
        abort(404, description="Товар не найден")
    removed = next((p for p in items if p.get("id") == pid), {})
    save_products(new_items)
    purge_unused_images(removed.get("images") or [])
    try:
        delete_ratings_for_product(pid)         # оценки удалённого товара больше не нужны
    except Exception:
        log.exception("Не удалось удалить оценки товара %s", pid)
    return jsonify({"ok": True})


@app.route("/api/admin/upload", methods=["POST"])
def admin_upload():
    require_admin()
    file = request.files.get("file")
    if not file or not file.filename:
        abort(400, description="Файл не передан")
    ext = os.path.splitext(file.filename)[1].lower()
    if ext not in ALLOWED_IMAGE_EXT:
        abort(400, description="Недопустимый формат файла")
    data, content_type, ext = prepare_image(file.read(), ext)
    filename = f"{uuid.uuid4().hex}{ext}"
    with DocSession() as db:
        try:
            db.add(StoredImage(filename=filename, content_type=content_type, data=data))
            db.commit()
        except Exception:
            db.rollback()
            log.exception("Не удалось сохранить фото в базе")
            return jsonify({"error": "Не удалось сохранить фото"}), 500
    return jsonify({"url": f"/uploads/{filename}"}), 201


@app.route("/api/admin/promos", methods=["GET"])
def admin_get_promos():
    require_admin()
    promos = load_promos()
    promos.sort(key=lambda p: p.get("id", 0), reverse=True)
    return jsonify(promos)


@app.route("/api/admin/promos", methods=["POST"])
@locked
def admin_create_promo():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}

    code = (data.get("code") or "").strip().upper()
    if not code:
        abort(400, description="Укажите код промокода")

    promo_type = (data.get("type") or "").strip().lower()
    if promo_type not in ALLOWED_PROMO_TYPES:
        abort(400, description="Некорректный тип скидки")

    try:
        value = float(data.get("value"))
    except (TypeError, ValueError):
        abort(400, description="Укажите значение скидки")
    if value <= 0:
        abort(400, description="Значение скидки должно быть больше нуля")
    if promo_type == "percent" and value > 100:
        abort(400, description="Скидка в процентах не может быть больше 100")

    promos = load_promos()
    if any(p.get("code") == code for p in promos):
        abort(400, description="Такой промокод уже существует")

    new_id = (max([p.get("id", 0) for p in promos], default=0) + 1)
    promo = {
        "id": new_id,
        "code": code,
        "type": promo_type,
        "value": value,
        "active": bool(data.get("active", True)),
        "max_uses": sanitize_positive_int(data.get("max_uses")),
        "used_count": 0,
        "min_total": sanitize_positive_int(data.get("min_total")),
        "created_at": datetime.now(timezone.utc).isoformat(),
    }
    promos.append(promo)
    save_promos(promos)
    return jsonify(promo), 201


@app.route("/api/admin/promos/<int:pid>", methods=["PUT"])
@locked
def admin_update_promo(pid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    promos = load_promos()
    for p in promos:
        if p.get("id") == pid:
            if "code" in data:
                code = (data.get("code") or "").strip().upper()
                if not code:
                    abort(400, description="Укажите код промокода")
                if any(o.get("code") == code and o.get("id") != pid for o in promos):
                    abort(400, description="Такой промокод уже существует")
                p["code"] = code
            if "type" in data:
                promo_type = (data.get("type") or "").strip().lower()
                if promo_type not in ALLOWED_PROMO_TYPES:
                    abort(400, description="Некорректный тип скидки")
                p["type"] = promo_type
            if "value" in data:
                try:
                    value = float(data.get("value"))
                except (TypeError, ValueError):
                    abort(400, description="Укажите значение скидки")
                if value <= 0:
                    abort(400, description="Значение скидки должно быть больше нуля")
                if p.get("type") == "percent" and value > 100:
                    abort(400, description="Скидка в процентах не может быть больше 100")
                p["value"] = value
            if "active" in data:
                p["active"] = bool(data.get("active"))
            if "max_uses" in data:
                p["max_uses"] = sanitize_positive_int(data.get("max_uses"))
            if "min_total" in data:
                p["min_total"] = sanitize_positive_int(data.get("min_total"))
            save_promos(promos)
            return jsonify(p)
    abort(404, description="Промокод не найден")


@app.route("/api/admin/promos/<int:pid>", methods=["DELETE"])
@locked
def admin_delete_promo(pid):
    require_admin()
    promos = load_promos()
    new_promos = [p for p in promos if p.get("id") != pid]
    if len(new_promos) == len(promos):
        abort(404, description="Промокод не найден")
    save_promos(new_promos)
    return jsonify({"ok": True})


# =====================================================================
#  АКЦИИ И ОБЪЯВЛЕНИЯ
#  Хранятся в таблице announcements. Срок публикации — «настенное» время магазина
#  (SHOP_TIMEZONE) в формате YYYY-MM-DDTHH:MM; покупателям отдаются только те
#  объявления, которые сейчас включены и попадают в свой срок.
# =====================================================================

ANN_TITLE_MAX = 120
ANN_TEXT_MAX = 2000
ANN_DT_FORMAT = "%Y-%m-%dT%H:%M"
_RU_MONTHS = ("января", "февраля", "марта", "апреля", "мая", "июня",
              "июля", "августа", "сентября", "октября", "ноября", "декабря")


def _shop_now():
    """Текущее время магазина без часового пояса (для сравнения со сроками объявлений)."""
    try:
        from zoneinfo import ZoneInfo
        tz = ZoneInfo(os.environ.get("SHOP_TIMEZONE") or "Europe/Moscow")
    except Exception:
        tz = timezone(timedelta(hours=7))
    return datetime.now(tz).replace(tzinfo=None)


def sanitize_ann_datetime(raw, label):
    s = str(raw or "").strip().replace(" ", "T")
    if not s:
        return None
    for fmt in ("%Y-%m-%dT%H:%M", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d"):
        try:
            return datetime.strptime(s, fmt).strftime(ANN_DT_FORMAT)
        except ValueError:
            continue
    abort(400, description=f"Некорректная дата: {label}")


def sanitize_ann_link(raw):
    s = str(raw or "").strip()
    if not s:
        return ""
    if len(s) > 500:
        abort(400, description="Ссылка слишком длинная")
    if s.startswith("@"):
        if not re.fullmatch(r"@[A-Za-z0-9_]{3,64}", s):
            abort(400, description="Некорректный @username в ссылке")
        s = "https://t.me/" + s[1:]
    elif re.match(r"(?i)^(t\.me|telegram\.me)/", s):
        s = "https://" + s
    if not re.fullmatch(r"(?i)https?://[^\s]+", s):
        abort(400, description="Ссылка должна начинаться с https:// (или @username для Telegram)")
    return s


def sanitize_ann_image(raw):
    s = str(raw or "").strip()
    if not s:
        return ""
    if len(s) > 500 or not re.fullmatch(r"(?i)(/uploads/[A-Za-z0-9._-]+|https?://\S+)", s):
        abort(400, description="Некорректный адрес изображения")
    return s


def announcement_state(a, now=None):
    """disabled — выключено вручную; scheduled — ещё не началось; expired — срок вышел; active — показывается."""
    if not a.get("active", True):
        return "disabled"
    now_s = (now or _shop_now()).strftime(ANN_DT_FORMAT)
    start, end = a.get("starts_at"), a.get("ends_at")
    if start and now_s < start:
        return "scheduled"
    if end and now_s >= end:
        return "expired"
    return "active"


def _ann_ends_label(a):
    end = a.get("ends_at")
    if not end:
        return ""
    try:
        dt = datetime.strptime(end, ANN_DT_FORMAT)
    except ValueError:
        return ""
    label = f"до {dt.day} {_RU_MONTHS[dt.month - 1]}"
    if dt.year != _shop_now().year:
        label += f" {dt.year}"
    if (dt.hour, dt.minute) not in ((0, 0), (23, 59)):
        label += f", {dt:%H:%M}"
    return label


def _ann_sort_key(a):
    return (0 if a.get("pinned") else 1, -int(a.get("id", 0)))      # закреплённые сверху, затем новые


def public_announcement(a):
    return {"id": a["id"], "title": a.get("title") or "", "text": a.get("text") or "",
            "image": a.get("image") or "", "link": a.get("link") or "",
            "pinned": bool(a.get("pinned")), "ends_label": _ann_ends_label(a)}


def admin_announcement(a, now=None):
    out = dict(a)
    out["state"] = announcement_state(a, now)
    out["ends_label"] = _ann_ends_label(a)
    return out


def _ann_apply(a, data):
    """Проверяет и записывает в объявление только те поля, что пришли в data."""
    if "title" in data:
        title = " ".join(str(data.get("title") or "").split())
        if not title:
            abort(400, description="Укажите заголовок")
        if len(title) > ANN_TITLE_MAX:
            abort(400, description=f"Заголовок — не длиннее {ANN_TITLE_MAX} символов")
        a["title"] = title
    if "text" in data:
        text = str(data.get("text") or "").replace("\r\n", "\n").strip()
        if len(text) > ANN_TEXT_MAX:
            abort(400, description=f"Текст — не длиннее {ANN_TEXT_MAX} символов")
        a["text"] = text
    if "image" in data:
        a["image"] = sanitize_ann_image(data.get("image"))
    if "link" in data:
        a["link"] = sanitize_ann_link(data.get("link"))
    if "starts_at" in data:
        a["starts_at"] = sanitize_ann_datetime(data.get("starts_at"), "начало публикации")
    if "ends_at" in data:
        a["ends_at"] = sanitize_ann_datetime(data.get("ends_at"), "окончание публикации")
    if a.get("starts_at") and a.get("ends_at") and a["ends_at"] <= a["starts_at"]:
        abort(400, description="Окончание публикации должно быть позже начала")
    if "active" in data:
        a["active"] = bool(data.get("active"))
    if "pinned" in data:
        a["pinned"] = bool(data.get("pinned"))


@app.route("/api/announcements", methods=["GET"])
def public_announcements():
    """Объявления, которые покупатель видит сейчас: включены и в пределах срока публикации."""
    now = _shop_now()
    items = [a for a in load_announcements() if announcement_state(a, now) == "active"]
    items.sort(key=_ann_sort_key)
    resp = jsonify([public_announcement(a) for a in items])
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/admin/announcements", methods=["GET"])
def admin_get_announcements():
    require_admin()
    now = _shop_now()
    items = load_announcements()
    items.sort(key=_ann_sort_key)
    return jsonify([admin_announcement(a, now) for a in items])


@app.route("/api/admin/announcements", methods=["POST"])
@locked
def admin_create_announcement():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    if not str(data.get("title") or "").strip():
        abort(400, description="Укажите заголовок")
    items = load_announcements()
    now_iso = datetime.now(timezone.utc).isoformat()
    ann = {"id": max([x.get("id", 0) for x in items], default=0) + 1,
           "title": "", "text": "", "image": "", "link": "",
           "starts_at": None, "ends_at": None, "active": True, "pinned": False,
           "created_at": now_iso, "updated_at": now_iso}
    _ann_apply(ann, data)
    items.append(ann)
    save_announcements(items)
    return jsonify(admin_announcement(ann)), 201


@app.route("/api/admin/announcements/<int:aid>", methods=["PUT"])
@locked
def admin_update_announcement(aid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_announcements()
    for a in items:
        if a.get("id") == aid:
            old_image = a.get("image")
            _ann_apply(a, data)
            a["updated_at"] = datetime.now(timezone.utc).isoformat()
            save_announcements(items)
            if old_image and old_image != a.get("image"):
                purge_unused_images([old_image])          # заменённое фото больше не нужно
            return jsonify(admin_announcement(a))
    abort(404, description="Объявление не найдено")


@app.route("/api/admin/announcements/<int:aid>", methods=["DELETE"])
@locked
def admin_delete_announcement(aid):
    require_admin()
    items = load_announcements()
    removed = next((a for a in items if a.get("id") == aid), None)
    if removed is None:
        abort(404, description="Объявление не найдено")
    save_announcements([a for a in items if a.get("id") != aid])
    if removed.get("image"):
        purge_unused_images([removed["image"]])
    return jsonify({"ok": True})


@app.route("/api/admin/orders", methods=["GET"])
def admin_get_orders():
    require_admin()
    orders = load_orders()
    orders.sort(key=lambda o: o.get("id", 0), reverse=True)
    cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in load_products()}
    return jsonify([admin_order(o, cost_by_id) for o in orders])


# --- Топ товаров по периодам --------------------------------------------

try:
    from zoneinfo import ZoneInfo
    SHOP_TZ = ZoneInfo(os.environ.get("SHOP_TIMEZONE") or "Europe/Moscow")   # границы «сегодня/месяца»
except Exception:
    SHOP_TZ = timezone.utc

TOP_LIMIT = 10


def _order_dt(o):
    try:
        dt = datetime.fromisoformat(str(o.get("created_at")))
    except (TypeError, ValueError):
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(SHOP_TZ)


def _top_products(orders, cost_by_id, names_by_id):
    """Топ товаров по продажам для списка заказов: штуки, выручка, прибыль."""
    stats = {}
    for raw in orders:
        o = admin_order(raw, cost_by_id)
        for i in o.get("items") or []:
            if not isinstance(i, dict):
                continue
            try:
                pid = int(i.get("id"))
            except (TypeError, ValueError):
                pid = None
            try:
                qty = int(i.get("qty") or 1)
                price = float(i.get("price") or 0)
            except (TypeError, ValueError):
                continue
            st = stats.setdefault(pid if pid is not None else ("name", i.get("name")), {
                "product_id": pid, "name": names_by_id.get(pid) or i.get("name") or "—",
                "units": 0, "revenue": 0.0, "profit": 0.0, "profit_complete": True})
            st["units"] += qty
            st["revenue"] += price * qty
            if i.get("profit") is None:
                st["profit_complete"] = False
            else:
                st["profit"] += i["profit"]
    top = sorted(stats.values(), key=lambda s: (-s["units"], -s["revenue"], str(s["name"])))[:TOP_LIMIT]
    for n, st in enumerate(top, 1):
        st["rank"] = n
        st["revenue"] = _num(round(st["revenue"], 2))
        st["profit"] = _num(round(st["profit"], 2))
    return top


@app.route("/api/admin/top-products", methods=["GET"])
def admin_top_products():
    """Топ товаров за сегодня / 7 дней / текущий месяц / всё время (только администратор).
    Учитываются только подтверждённые заказы (принят, выполнен); отменённые и необработанные — нет."""
    require_admin()
    products = load_products()
    cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in products}
    names_by_id = {p.get("id"): p.get("name") for p in products}

    now = datetime.now(SHOP_TZ)
    today = now.replace(hour=0, minute=0, second=0, microsecond=0)
    starts = {
        "today": today,
        "week": today - timedelta(days=6),          # сегодня и 6 предыдущих дней
        "month": today.replace(day=1),
        "all": None,
    }
    confirmed = []
    for o in load_orders():
        if o.get("status") in ACCEPTED_STATUSES:
            confirmed.append((o, _order_dt(o)))

    result = {}
    for key, start in starts.items():
        chosen = [o for o, dt in confirmed if start is None or (dt is not None and dt >= start)]
        result[key] = {"orders": len(chosen), "products": _top_products(chosen, cost_by_id, names_by_id)}
    return jsonify(result)


# --- Районы доставки (админка) -------------------------------------------

def _district_name(raw):
    return " ".join(str(raw or "").split())[:64]


def _district_out(x):
    d = dict(x)
    d["payment"] = district_payment(x)
    return d


def _district_dup(items, name, skip_id=None):
    return any(x.get("id") != skip_id and str(x.get("name", "")).casefold() == name.casefold() for x in items)


@app.route("/api/admin/districts", methods=["GET"])
def admin_get_districts():
    require_admin()
    return jsonify([_district_out(x) for x in load_districts()])


@app.route("/api/admin/districts", methods=["POST"])
@locked
def admin_create_district():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    name = _district_name(data.get("name"))
    if not name:
        abort(400, description="Укажите название района")
    fee = sanitize_fee(data.get("fee"))
    if fee is None:
        abort(400, description="Укажите цену доставки (число от 0)")
    items = load_districts()
    if _district_dup(items, name):
        abort(400, description="Район с таким названием уже есть")
    payment = data.get("payment", "both")
    if payment not in PAYMENT_MODES:
        abort(400, description="Некорректный способ оплаты")
    district = {"id": max([x.get("id", 0) for x in items], default=0) + 1,
                "name": name, "fee": fee, "active": bool(data.get("active", True)), "payment": payment}
    items.append(district)
    save_districts(items)
    return jsonify(_district_out(district)), 201


@app.route("/api/admin/districts/<int:did>", methods=["PUT"])
@locked
def admin_update_district(did):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_districts()
    for x in items:
        if x.get("id") == did:
            if "name" in data:
                name = _district_name(data.get("name"))
                if not name:
                    abort(400, description="Укажите название района")
                if _district_dup(items, name, skip_id=did):
                    abort(400, description="Район с таким названием уже есть")
                x["name"] = name
            if "fee" in data:
                fee = sanitize_fee(data.get("fee"))
                if fee is None:
                    abort(400, description="Укажите цену доставки (число от 0)")
                x["fee"] = fee
            if "active" in data:
                x["active"] = bool(data.get("active"))
            if "payment" in data:
                if data.get("payment") not in PAYMENT_MODES:
                    abort(400, description="Некорректный способ оплаты")
                x["payment"] = data.get("payment")
            save_districts(items)
            return jsonify(_district_out(x))
    abort(404, description="Район не найден")


@app.route("/api/admin/districts/<int:did>", methods=["DELETE"])
@locked
def admin_delete_district(did):
    require_admin()
    items = load_districts()
    new_items = [x for x in items if x.get("id") != did]
    if len(new_items) == len(items):
        abort(404, description="Район не найден")
    save_districts(new_items)      # в старых заказах район и цена остаются как были
    return jsonify({"ok": True})


# --- Свои пункты выдачи (админка) ----------------------------------------

def _pp_clean(data, partial=False):
    """Проверяет поля пункта выдачи; возвращает dict только с переданными полями."""
    out = {}
    if not partial or "name" in data:
        name = " ".join(str(data.get("name") or "").split())[:80]
        if not name:
            abort(400, description="Укажите название пункта")
        out["name"] = name
    if not partial or "address" in data:
        addr = " ".join(str(data.get("address") or "").split())[:200]
        if not addr:
            abort(400, description="Укажите адрес пункта")
        out["address"] = addr
    if not partial or "hours" in data:
        out["hours"] = " ".join(str(data.get("hours") or "").split())[:120]
    if not partial or "lat" in data or "lng" in data:
        try:
            lat, lng = float(data.get("lat")), float(data.get("lng"))
        except (TypeError, ValueError):
            abort(400, description="Поставьте точку на карте")
        if not (-90 <= lat <= 90 and -180 <= lng <= 180):
            abort(400, description="Некорректные координаты")
        out["lat"], out["lng"] = round(lat, 6), round(lng, 6)
    return out


@app.route("/api/admin/pickup-points", methods=["GET"])
def admin_get_pickup_points():
    require_admin()
    return jsonify(load_pickup_points())


@app.route("/api/admin/pickup-points", methods=["POST"])
@locked
def admin_create_pickup_point():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_pickup_points()
    point = {"id": max([x.get("id", 0) for x in items], default=0) + 1, "active": bool(data.get("active", True))}
    point.update(_pp_clean(data))
    items.append(point)
    save_pickup_points(items)
    return jsonify(point), 201


@app.route("/api/admin/pickup-points/<int:pid>", methods=["PUT"])
@locked
def admin_update_pickup_point(pid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_pickup_points()
    for x in items:
        if x.get("id") == pid:
            x.update(_pp_clean(data, partial=True))
            if "active" in data:
                x["active"] = bool(data.get("active"))
            save_pickup_points(items)
            return jsonify(x)
    abort(404, description="Пункт не найден")


@app.route("/api/admin/pickup-points/<int:pid>", methods=["DELETE"])
@locked
def admin_delete_pickup_point(pid):
    require_admin()
    items = load_pickup_points()
    new_items = [x for x in items if x.get("id") != pid]
    if len(new_items) == len(items):
        abort(404, description="Пункт не найден")
    save_pickup_points(new_items)      # в старых заказах адрес пункта остаётся как был
    return jsonify({"ok": True})


@app.route("/api/admin/sales", methods=["GET"])
def admin_sales():
    """Статистика продаж товаров (только администратор). Отменённые и отклонённые заказы не учитываются.
    Выручка = сумма (цена × количество) по позициям; прибыль = выручка − закупка (по позициям, где закупка задана)."""
    require_admin()
    products_by_id = {p.get("id"): p for p in load_products()}
    cost_by_id = {pid: sanitize_cost_price(p.get("cost_price")) for pid, p in products_by_id.items()}
    stats = {}
    orders_count = units = 0
    revenue = profit = 0.0
    profit_complete = True
    for raw in load_orders():
        if raw.get("status") in CANCEL_STATUSES:
            continue
        o = admin_order(raw, cost_by_id)
        orders_count += 1
        for i in o.get("items") or []:
            if not isinstance(i, dict):
                continue
            try:
                pid = int(i.get("id"))
            except (TypeError, ValueError):
                pid = None
            try:
                qty = int(i.get("qty") or 1)
                price = float(i.get("price") or 0)
            except (TypeError, ValueError):
                continue
            key = pid if pid is not None else ("name", i.get("name"))
            st = stats.setdefault(key, {
                "product_id": pid,
                "name": (products_by_id.get(pid) or {}).get("name") or i.get("name") or "—",
                "category": (products_by_id.get(pid) or {}).get("category") or "",
                "units": 0, "orders": set(), "revenue": 0.0, "profit": 0.0, "profit_complete": True,
            })
            st["units"] += qty
            st["orders"].add(o.get("id"))
            st["revenue"] += price * qty
            units += qty
            revenue += price * qty
            if i.get("profit") is None:
                st["profit_complete"] = False
                profit_complete = False
            else:
                st["profit"] += i["profit"]
                profit += i["profit"]
    ranking = sorted(stats.values(), key=lambda s: (-s["units"], -s["revenue"], str(s["name"])))
    for n, st in enumerate(ranking, 1):
        st["rank"] = n
        st["orders"] = len(st["orders"])
        st["revenue"] = _num(round(st["revenue"], 2))
        st["profit"] = _num(round(st["profit"], 2))
    return jsonify({
        "orders": orders_count,
        "units": units,
        "revenue": _num(round(revenue, 2)),
        "profit": _num(round(profit, 2)),
        "profit_complete": profit_complete,     # False — у части проданных товаров не задана закупочная цена
        "products": ranking,
    })


@app.route("/api/admin/orders/<int:oid>/status", methods=["PUT"])
@locked
def admin_update_order_status(oid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    status = (data.get("status") or "").strip()
    if status not in ALL_STATUSES:
        abort(400, description="Некорректный статус")
    orders = load_orders()
    for o in orders:
        if o.get("id") == oid:
            err, changed = set_order_status(o, status, "admin")   # склад и баллы следуют за статусом
            if err:
                abort(400, description=err)
            if changed:
                save_orders(orders)
                notify_customer_status(o)          # клиенту — уведомление с новым статусом
            return jsonify(admin_order(o))
    abort(404, description="Заказ не найден")


@app.route("/api/admin/orders/<int:oid>/message", methods=["POST"])
@locked
def admin_message_customer(oid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    text = (data.get("text") or "").strip()
    if not text:
        abort(400, description="Введите текст сообщения")

    orders = load_orders()
    order = next((o for o in orders if o.get("id") == oid), None)
    if not order:
        abort(404, description="Заказ не найден")

    chat_id = order.get("customer_chat_id")
    if not chat_id:
        abort(400, description="У этого заказа нет чата с покупателем в Telegram")

    try:
        bot.send_message(
            chat_id,
            f"💬 Сообщение от CLOUDS IN DEMU по заказу CD-{oid}:\n\n{text}"
        )
    except Exception as e:
        abort(400, description=f"Не удалось отправить сообщение: {e}")

    order.setdefault("messages", []).append({
        "text": text,
        "at": datetime.now(timezone.utc).isoformat(),
    })
    if order.get("status") == "new":
        order["status"] = "contacted"
        _hist = order.setdefault("status_history", [])
        if not _hist and order.get("created_at"):
            _hist.append({"status": "new", "at": order["created_at"], "by": "customer"})
        order["status_changed_at"] = _now_iso()
        _hist.append({"status": "contacted", "at": order["status_changed_at"], "by": "admin"})
    save_orders(orders)
    return jsonify(admin_order(order))


# --- Управление баллами покупателей (админка) -----------------------------

def _loyalty_customers():
    """Покупатели с балансом + данные из их заказов (имя, @username, резерв баллов)."""
    with DocSession() as db:
        rows = [(u.telegram_id, int(u.points_balance or 0), float(u.total_spent or 0), u.created_at)
                for u in db.query(LoyaltyUser).all()]
    info = {}
    for o in sorted(load_orders(), key=lambda x: x.get("id", 0)):
        tg = o.get("customer_chat_id")
        if not tg:
            continue
        d = info.setdefault(tg, {"orders": 0, "reserved": 0, "name": "", "username": "", "phone": "", "last_order": None})
        d["orders"] += 1
        d["name"] = o.get("name") or d["name"]
        d["username"] = o.get("customer_username") or d["username"]
        d["phone"] = o.get("phone") or d["phone"]
        d["last_order"] = o.get("created_at") or d["last_order"]
        if o.get("status") in PENDING_STATUSES and o.get("loyalty_applied"):
            d["reserved"] += int(o.get("points_spent") or 0)
    out = []
    for tg, bal, spent, created in rows:
        d = info.get(tg, {})
        if not bal and not d:        # открыл магазин, но баллов и заказов нет — не показываем
            continue
        out.append({
            "telegram_id": tg, "points_balance": bal, "total_spent": round(spent, 2),
            "name": d.get("name", ""), "username": d.get("username", ""), "phone": d.get("phone", ""),
            "orders": d.get("orders", 0), "reserved": d.get("reserved", 0),
            "last_order": d.get("last_order"),
        })
    out.sort(key=lambda c: (-c["points_balance"], -c["orders"]))
    return out


@app.route("/api/admin/loyalty", methods=["GET"])
def admin_get_loyalty():
    require_admin()
    customers = _loyalty_customers()
    return jsonify({
        "customers": customers,
        "point_value": POINT_VALUE,
        "total_points": sum(c["points_balance"] for c in customers),
        "with_points": sum(1 for c in customers if c["points_balance"] > 0),
    })


@app.route("/api/admin/loyalty/<int:tg_id>/history", methods=["GET"])
def admin_loyalty_history(tg_id):
    require_admin()
    with DocSession() as db:
        rows = (db.query(LoyaltyLog).filter(LoyaltyLog.telegram_id == tg_id)
                .order_by(LoyaltyLog.id.desc()).limit(60).all())
        return jsonify([{
            "id": r.id, "delta": r.delta, "balance_after": r.balance_after, "kind": r.kind,
            "note": r.note or "", "at": r.created_at.isoformat() if r.created_at else None,
        } for r in rows])


@app.route("/api/admin/loyalty/<int:tg_id>/adjust", methods=["POST"])
def admin_loyalty_adjust(tg_id):
    """Начислить / списать / установить / обнулить баллы покупателя."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    action = (data.get("action") or "").strip()
    if action not in ("add", "subtract", "set", "reset"):
        abort(400, description="Некорректное действие")
    note = (data.get("note") or "").strip()[:200]

    amount = 0
    if action != "reset":
        try:
            amount = int(float(data.get("amount")))
        except (TypeError, ValueError):
            abort(400, description="Укажите количество баллов целым числом")
        if amount < 0 or (amount == 0 and action != "set"):
            abort(400, description="Количество баллов должно быть больше нуля")
        if amount > MAX_ADMIN_POINTS:
            abort(400, description="Слишком большое значение")

    try:
        old, new = loyalty_admin_adjust(tg_id, action, amount, note or "Корректировка администратором")
    except Exception:
        log.exception("Не удалось изменить баланс баллов")
        return jsonify({"error": "Не удалось изменить баланс, попробуйте ещё раз"}), 500

    delta = new - old
    notified = False
    if delta and data.get("notify"):
        if delta > 0:
            text = f"🎁 Вам начислено {delta} б. Баланс: {new} б."
        else:
            text = f"ℹ️ С вашего баланса списано {-delta} б. Баланс: {new} б."
        if note:
            text += f"\nПричина: {note}"
        try:
            bot.send_message(tg_id, text)
            notified = True
        except Exception as e:
            log.warning("Не удалось уведомить покупателя %s: %s", tg_id, e)

    return jsonify({"ok": True, "telegram_id": tg_id, "old_balance": old, "points_balance": new,
                    "delta": delta, "notified": notified})


# --- Чёрный список: админ-API --------------------------------------------------

def _blocked_out(b, orders_by_cid):
    mine = orders_by_cid.get(b.telegram_id, [])
    return {"telegram_id": b.telegram_id, "username": b.username, "name": b.first_name,
            "reason": b.reason or "", "blocked_by": b.blocked_by, "blocked_at": _iso(b.blocked_at),
            "orders_count": len(mine)}


@app.route("/api/admin/blacklist", methods=["GET"])
def admin_get_blacklist():
    require_admin()
    try:
        with DocSession() as db:
            rows = db.query(BlockedUser).order_by(BlockedUser.blocked_at.desc(), BlockedUser.id.desc()).all()
        by_cid = {}
        for o in load_orders():
            if o.get("customer_chat_id"):
                by_cid.setdefault(o["customer_chat_id"], []).append(o)
        return jsonify([_blocked_out(b, by_cid) for b in rows])
    except Exception:
        log.exception("Не удалось загрузить чёрный список")
        return jsonify({"error": "Не удалось загрузить чёрный список"}), 500


@app.route("/api/admin/blacklist", methods=["POST"])
def admin_add_blacklist():
    """Тело: {telegram_id | username | order_id, reason?}. Клиента находим по ID, @нику или заказу."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    reason = data.get("reason")
    tg_id, username, name = None, None, None

    if data.get("order_id") not in (None, ""):
        try:
            oid = int(data.get("order_id"))
        except (TypeError, ValueError):
            abort(400, description="Некорректный номер заказа")
        o = next((x for x in load_orders() if x.get("id") == oid), None)
        if o is None:
            abort(404, description="Заказ не найден")
        tg_id = o.get("customer_chat_id")
        if not tg_id:
            abort(400, description="Клиент открыл магазин вне Telegram — у него нет Telegram ID, блокировать нечего")
        username, name = o.get("customer_username"), o.get("name")
    else:
        raw = str(data.get("telegram_id") or data.get("username") or "").strip()
        if not raw:
            abort(400, description="Укажите Telegram ID или @username клиента")
        if raw.lstrip("@").isdigit() and not raw.startswith("@"):
            tg_id = int(raw)
        else:
            uname = raw.lstrip("@").lower()
            with DocSession() as db:
                bu = db.query(BotUser).filter(func.lower(BotUser.username) == uname).first()
                if bu is not None:
                    tg_id = bu.telegram_id
            if tg_id is None:
                for o in load_orders():
                    if (o.get("customer_username") or "").lower() == uname and o.get("customer_chat_id"):
                        tg_id = o["customer_chat_id"]
                        break
            if tg_id is None:
                abort(404, description=f"@{uname} не найден среди покупателей. Введите числовой Telegram ID.")
            username = uname

    ok, err = block_user(tg_id, reason, by="admin", username=username, name=name)
    if not ok:
        abort(400, description=err)
    return jsonify({"ok": True, "telegram_id": int(tg_id)})


@app.route("/api/admin/blacklist/<int:tg_id>", methods=["DELETE"])
def admin_remove_blacklist(tg_id):
    require_admin()
    if not unblock_user(tg_id):
        abort(404, description="Этого клиента нет в чёрном списке")
    return jsonify({"ok": True})


@app.route("/api/admin/questions", methods=["GET"])
def admin_get_questions():
    require_admin()
    questions = load_questions()
    questions.sort(key=lambda q: q.get("id", 0), reverse=True)
    return jsonify(questions)


@app.route("/api/admin/questions/<int:qid>/message", methods=["POST"])
@locked
def admin_message_question(qid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    text = (data.get("text") or "").strip()
    if not text:
        abort(400, description="Введите текст ответа")

    questions = load_questions()
    q = next((x for x in questions if x.get("id") == qid), None)
    if not q:
        abort(404, description="Вопрос не найден")

    chat_id = q.get("customer_chat_id")
    if not chat_id:
        abort(400, description="У этого вопроса нет чата с покупателем в Telegram")

    try:
        bot.send_message(
            chat_id,
            f"💬 Ответ от CLOUDS IN DEMU по товару «{q.get('product_name','')}»:\n\n{text}"
        )
    except Exception as e:
        abort(400, description=f"Не удалось отправить ответ: {e}")

    q.setdefault("messages", []).append({
        "text": text,
        "at": datetime.now(timezone.utc).isoformat(),
    })
    q["status"] = "answered"
    save_questions(questions)
    return jsonify(q)


@app.route(f"/webhook/{BOT_TOKEN}", methods=["POST"])
def webhook():
    if request.headers.get("content-type") != "application/json":
        abort(403)
    update = telebot.types.Update.de_json(request.get_data().decode("utf-8"))
    try:                                   # заблокированным бот не отвечает и ничего о них не запоминает
        _bsrc = update.message or update.callback_query or update.my_chat_member
        _bu = getattr(_bsrc, "from_user", None)
        if _bu is not None and is_blocked(_bu.id):
            return "OK", 200
    except Exception:
        log.exception("blacklist in webhook")
    try:                                   # любое сообщение/кнопка в личке = человек есть в списке рассылки
        _src = update.message or update.callback_query
        if _src is not None and getattr(_src, "from_user", None) is not None:
            _chat = getattr(_src, "chat", None) or getattr(getattr(_src, "message", None), "chat", None)
            if _chat is None or _chat.type == "private":
                register_bot_user(_src.from_user)
    except Exception:
        log.exception("register in webhook")
    bot.process_new_updates([update])
    return "OK", 200


@app.errorhandler(400)
@app.errorhandler(401)
@app.errorhandler(413)
@app.errorhandler(403)
@app.errorhandler(404)
def handle_api_errors(err):
    if request.path.startswith("/api/"):
        return jsonify({"error": getattr(err, "description", str(err))}), err.code
    return err


def setup_webhook():
    if not BASE_URL:
        log.warning("WEBHOOK_URL / RENDER_EXTERNAL_URL не заданы — вебхук не установлен.")
        return
    url = f"{BASE_URL}/webhook/{BOT_TOKEN}"
    bot.remove_webhook()
    bot.set_webhook(url=url, allowed_updates=["message", "callback_query", "my_chat_member"])
    log.info("Webhook установлен: %s", url)


mark_stale_broadcasts()
backfill_bot_users_once()
setup_webhook()
start_cart_reminders()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    app.run(host="0.0.0.0", port=port)
