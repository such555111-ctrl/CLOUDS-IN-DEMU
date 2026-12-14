"""Пункты выдачи СДЭК и 5Post для карты в оформлении заказа.

Как работает:
  * при первом запросе в фоне скачиваются ВСЕ пункты выбранной службы (через её API),
    кладутся в память (и в файл-кэш во временной папке) на CACHE_TTL секунд;
  * карта запрашивает только те точки, что попали в видимую область (bbox) — это быстро
    и позволяет «двигать карту» по любому городу России;
  * ключи API задаются переменными окружения (см. render.yaml). Нет ключа — служба скрыта.
"""
import os
import json
import time
import logging
import tempfile
import threading
import urllib.parse
import urllib.request

log = logging.getLogger("clouds_in_demu.pvz")

CDEK_CLIENT_ID = (os.environ.get("CDEK_CLIENT_ID") or "").strip()
CDEK_CLIENT_SECRET = (os.environ.get("CDEK_CLIENT_SECRET") or "").strip()
CDEK_API_URL = (os.environ.get("CDEK_API_URL") or "https://api.cdek.ru/v2").rstrip("/")

FIVEPOST_API_KEY = (os.environ.get("FIVEPOST_API_KEY") or "").strip()
FIVEPOST_API_URL = (os.environ.get("FIVEPOST_API_URL") or "https://api-omni.x5.ru").rstrip("/")

CACHE_TTL = int(os.environ.get("PVZ_CACHE_TTL") or 12 * 3600)
HTTP_TIMEOUT = 30
MAX_POINTS_IN_VIEW = 400          # сколько точек отдаём карте за один запрос

PROVIDERS = {
    "cdek": "СДЭК",
    "5post": "5Post",
}

_lock = threading.Lock()
_cache = {}      # provider -> {"ts": float, "points": [...], "loading": bool, "error": str|None}


def configured():
    """Какие службы настроены (есть ключи)."""
    return {
        "cdek": bool(CDEK_CLIENT_ID and CDEK_CLIENT_SECRET),
        "5post": bool(FIVEPOST_API_KEY),
    }


# ---------------------------------------------------------------------
#  HTTP
# ---------------------------------------------------------------------
def _http(url, data=None, headers=None, method=None):
    req = urllib.request.Request(url, data=data, headers=headers or {}, method=method)
    with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
        body = resp.read().decode("utf-8")
        return json.loads(body) if body else None, dict(resp.headers)


def _num(v):
    try:
        f = float(v)
    except (TypeError, ValueError):
        return None
    return f


def _pick(d, *keys):
    for k in keys:
        if isinstance(d, dict) and d.get(k) not in (None, ""):
            return d.get(k)
    return None


# ---------------------------------------------------------------------
#  СДЭК
#  Точка: [id, lat, lng, название, адрес, режим работы, тип]
# ---------------------------------------------------------------------
def _cdek_token():
    body = urllib.parse.urlencode({
        "grant_type": "client_credentials",
        "client_id": CDEK_CLIENT_ID,
        "client_secret": CDEK_CLIENT_SECRET,
    }).encode()
    data, _ = _http(CDEK_API_URL + "/oauth/token", data=body,
                    headers={"Content-Type": "application/x-www-form-urlencoded"}, method="POST")
    token = (data or {}).get("access_token")
    if not token:
        raise RuntimeError("СДЭК не выдал токен — проверьте CDEK_CLIENT_ID / CDEK_CLIENT_SECRET")
    return token


def _load_cdek():
    token = _cdek_token()
    points, page, total_pages = [], 0, 1
    while page < total_pages and page < 80:
        q = urllib.parse.urlencode({"country_code": "RU", "type": "ALL", "size": 1000, "page": page})
        data, hdr = _http(CDEK_API_URL + "/deliverypoints?" + q, headers={"Authorization": "Bearer " + token})
        hl = {k.lower(): v for k, v in hdr.items()}
        try:
            total_pages = int(hl.get("x-total-pages") or 1)
        except ValueError:
            total_pages = 1
        if not isinstance(data, list) or not data:
            break
        for it in data:
            loc = it.get("location") or {}
            lat, lng = _num(loc.get("latitude")), _num(loc.get("longitude"))
            code = it.get("code")
            if lat is None or lng is None or not code:
                continue
            kind = "Постамат СДЭК" if it.get("type") == "POSTAMAT" else "Пункт выдачи СДЭК"
            addr = loc.get("address_full") or loc.get("address") or ""
            points.append([str(code), round(lat, 6), round(lng, 6), kind, str(addr),
                           str(it.get("work_time") or ""), "postamat" if it.get("type") == "POSTAMAT" else "pvz"])
        page += 1
    return points


# ---------------------------------------------------------------------
#  5Post
# ---------------------------------------------------------------------
def _fivepost_token():
    url = f"{FIVEPOST_API_URL}/jwt-generate-claims/rs256/1?apikey={urllib.parse.quote(FIVEPOST_API_KEY)}"
    data, _ = _http(url, data=b"subject=OpenAPI&audience=A122019!",
                    headers={"Content-Type": "application/x-www-form-urlencoded"}, method="POST")
    token = (data or {}).get("jwt")
    if not token:
        raise RuntimeError("5Post не выдал токен — проверьте FIVEPOST_API_KEY")
    return token


def _load_fivepost():
    token = _fivepost_token()
    points, page, total_pages = [], 0, 1
    while page < total_pages and page < 80:
        body = json.dumps({"pageSize": 1000, "pageNumber": page}).encode()
        data, _ = _http(FIVEPOST_API_URL + "/api/v1/pickuppoints/query", data=body, method="POST",
                        headers={"Content-Type": "application/json", "Authorization": "Bearer " + token})
        data = data or {}
        try:
            total_pages = int(data.get("totalPages") or 1)
        except (TypeError, ValueError):
            total_pages = 1
        content = data.get("content") or []
        if not content:
            break
        for it in content:
            addr = it.get("address") if isinstance(it.get("address"), dict) else {}
            lat = _num(_pick(addr, "lat", "latitude") if addr else None)
            lng = _num(_pick(addr, "lng", "lon", "longitude") if addr else None)
            if lat is None or lng is None:
                lat, lng = _num(_pick(it, "lat", "latitude")), _num(_pick(it, "lng", "lon", "longitude"))
            pid = _pick(it, "id", "mdmCode")
            if lat is None or lng is None or not pid:
                continue
            full = _pick(it, "fullAddress") or ", ".join(
                str(x) for x in (addr.get("city"), addr.get("street"), addr.get("house")) if x)
            partner = _pick(it, "partnerName", "name")
            title = "Пункт выдачи 5Post" + (f" ({partner})" if partner else "")
            hours = _pick(it, "workHours", "workingHours")
            if isinstance(hours, list):
                hours = "; ".join(str(h if not isinstance(h, dict) else
                                      f"{h.get('day','')} {h.get('opensAt','')}–{h.get('closesAt','')}") for h in hours[:7])
            points.append([str(pid), round(lat, 6), round(lng, 6), title, str(full or ""),
                           str(hours or ""), "pvz"])
        page += 1
    return points


_LOADERS = {"cdek": _load_cdek, "5post": _load_fivepost}


# ---------------------------------------------------------------------
#  Кэш
# ---------------------------------------------------------------------
def _cache_file(provider):
    return os.path.join(tempfile.gettempdir(), f"pvz_{provider}.json")


def _read_disk(provider):
    try:
        with open(_cache_file(provider), "r", encoding="utf-8") as f:
            d = json.load(f)
        if time.time() - d.get("ts", 0) < CACHE_TTL and d.get("points"):
            return d
    except Exception:
        pass
    return None


def _worker(provider):
    try:
        points = _LOADERS[provider]()
        if not points:
            raise RuntimeError("служба вернула пустой список пунктов")
        entry = {"ts": time.time(), "points": points, "loading": False, "error": None}
        try:
            with open(_cache_file(provider), "w", encoding="utf-8") as f:
                json.dump({"ts": entry["ts"], "points": points}, f, ensure_ascii=False)
        except Exception:
            pass
        with _lock:
            _cache[provider] = entry
        log.info("PVZ %s: загружено %d пунктов", provider, len(points))
    except Exception as e:                                   # noqa: BLE001
        log.exception("PVZ %s: не удалось загрузить пункты", provider)
        with _lock:
            old = _cache.get(provider) or {}
            _cache[provider] = {"ts": old.get("ts", 0), "points": old.get("points", []),
                                "loading": False, "error": f"{type(e).__name__}: {e}"[:300]}


def _ensure(provider):
    """Возвращает запись кэша; при необходимости запускает фоновую загрузку."""
    with _lock:
        e = _cache.get(provider)
        if e is None:
            disk = _read_disk(provider)
            if disk:
                e = _cache[provider] = {"ts": disk["ts"], "points": disk["points"], "loading": False, "error": None}
        fresh = e is not None and e["points"] and time.time() - e["ts"] < CACHE_TTL
        if e is not None and e.get("loading"):
            return e
        # после ошибки не долбим API чаще раза в минуту
        recently_failed = e is not None and e.get("error") and time.time() - e.get("fail_ts", 0) < 60
        if fresh or recently_failed:
            return e
        base = e or {"ts": 0, "points": [], "error": None}
        base = dict(base, loading=True, fail_ts=time.time() if base.get("error") else 0)
        _cache[provider] = base
    threading.Thread(target=_worker, args=(provider,), daemon=True).start()
    return base


def query(provider, south, west, north, east, limit=MAX_POINTS_IN_VIEW):
    """Точки внутри видимой области. Возвращает dict для JSON-ответа."""
    if provider not in PROVIDERS or not configured().get(provider):
        return {"error": "Служба доставки не настроена", "points": [], "loading": False}
    e = _ensure(provider)
    pts = e["points"]
    if not pts:
        return {"loading": bool(e.get("loading")), "error": e.get("error"), "points": []}
    inside = [p for p in pts if south <= p[1] <= north and west <= p[2] <= east]
    total = len(inside)
    if total > limit:                                        # самые близкие к центру карты
        cy, cx = (south + north) / 2, (west + east) / 2
        inside.sort(key=lambda p: (p[1] - cy) ** 2 + (p[2] - cx) ** 2)
        inside = inside[:limit]
    return {"loading": False, "error": None, "total": total, "points": inside}


def find(provider, point_id):
    """Пункт по id из кэша (None — если кэш ещё не загружен или такого пункта нет)."""
    e = _cache.get(provider)
    if not e or not e.get("points"):
        return None
    for p in e["points"]:
        if p[0] == point_id:
            return p
    return None


def cache_ready(provider):
    e = _cache.get(provider)
    return bool(e and e.get("points"))
