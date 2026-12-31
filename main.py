import base64
import ipaddress
import json
import os
import queue
import re
import select
import shutil
import socket
import ssl
import subprocess
import threading
import time
import traceback
import urllib.parse
import urllib.request
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    import certifi
    os.environ.setdefault("SSL_CERT_FILE", certifi.where())
    os.environ.setdefault("REQUESTS_CA_BUNDLE", certifi.where())
except Exception:
    pass

import yt_dlp

socket.setdefaulttimeout(20)

PORT = 8000
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CACHE_DIR = os.path.join(BASE_DIR, "cache")
os.makedirs(CACHE_DIR, exist_ok=True)

MAX_CACHE_FILES = 30
MAX_CACHE_BYTES = 300 * 1024 * 1024
MIN_DELETE_AGE_SEC = 1800

UA = "Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36"

FFMPEG_BIN = shutil.which("ffmpeg")
if not FFMPEG_BIN:
    for _cand in ("ffmpeg.bin", "ffmpeg"):
        _p = os.path.join(BASE_DIR, _cand)
        if os.path.exists(_p):
            try:
                os.chmod(_p, 0o755)
            except OSError:
                pass
            FFMPEG_BIN = _p
            break
HAS_FFMPEG = FFMPEG_BIN is not None

MIME = {
    "m4a": "audio/mp4",
    "mp3": "audio/mpeg",
    "mp4": "audio/mp4",
    "webm": "audio/webm",
    "ogg": "audio/ogg",
}

CACHE_GUARD = threading.RLock()
PROGRESS = {}
PROGRESS_LOCK = threading.Lock()

PRECACHE_QUEUE = queue.Queue()
PRECACHE_PENDING = set()
PRECACHE_LOCK = threading.Lock()
PRECACHE_WORKERS = 2

JOBS = {}
JOBS_LOCK = threading.RLock()

PROXY_URL = None
PROXY_SOCKS = None
PROXY_HTTP_LOCAL = None
PROXY_LOCK = threading.Lock()
PROXY_PORTS = [
    2080, 2081, 2082, 2086,
    1080, 1081, 1082,
    10808, 10809, 10807,
    7890, 7891, 7892,
    8889, 8080, 8118,
    20170, 20171,
    9050, 9150,
    12333, 12334,
]

SC_CLIENT_ID = None
SC_CLIENT_LOCK = threading.Lock()
INNERTUBE_KEY = "AIzaSyAO_FJ2SlqU8Q4STEHLGCilw_Y9_11qcW8"


class MediaJob:
    def __init__(self, video_id):
        self.video_id = str(video_id)
        self.cond = threading.Condition(JOBS_LOCK)
        self.frag_path = os.path.join(CACHE_DIR, f"{self.video_id}.frag.m4a")
        self.final_path = os.path.join(CACHE_DIR, f"{self.video_id}.m4a")
        self.status = "pending"
        self.percent = 0
        self.error = None
        self.done = False
        self.process = None
        self.duration = 0


def encode_sc_id(url):
    b = base64.urlsafe_b64encode(url.encode("utf-8")).decode("ascii").rstrip("=")
    return "sc_" + b


def decode_sc_id(video_id):
    vid = str(video_id)
    if not vid.startswith("sc_"):
        return None
    raw = vid[3:]
    pad = "=" * ((4 - len(raw) % 4) % 4)
    try:
        return base64.urlsafe_b64decode(raw + pad).decode("utf-8")
    except Exception:
        return None


def encode_rt_id(vid):
    return "rt_" + str(vid)


def is_rt_id(video_id):
    return str(video_id).startswith("rt_")


def _socks5_connect(socks_host, socks_port, host, port, timeout=8):
    s = socket.create_connection((socks_host, socks_port), timeout=timeout)
    s.settimeout(timeout)
    s.sendall(b"\x05\x01\x00")
    rep = s.recv(2)
    if len(rep) < 2 or rep[0] != 5 or rep[1] != 0:
        s.close()
        raise OSError("SOCKS5 auth failed")

    try:
        ip = ipaddress.ip_address(host)
        if ip.version == 4:
            addr = b"\x01" + ip.packed
        else:
            addr = b"\x04" + ip.packed
    except ValueError:
        hb = host.encode("utf-8")
        addr = b"\x03" + bytes([len(hb)]) + hb

    s.sendall(b"\x05\x01\x00" + addr + port.to_bytes(2, "big"))
    hdr = s.recv(4)
    if len(hdr) < 4 or hdr[1] != 0:
        s.close()
        raise OSError("SOCKS5 connect failed")
    atyp = hdr[3]
    if atyp == 1:
        s.recv(4 + 2)
    elif atyp == 4:
        s.recv(16 + 2)
    elif atyp == 3:
        ln = s.recv(1)[0]
        s.recv(ln + 2)
    return s


def _probe_http_connect(port):
    for host, target_port in [("1.1.1.1", 443), ("rutube.ru", 443)]:
        try:
            s = socket.create_connection(("127.0.0.1", port), timeout=0.5)
            s.settimeout(0.8)
            s.sendall(
                f"CONNECT {host}:{target_port} HTTP/1.1\r\nHost: {host}:{target_port}\r\n\r\n".encode()
            )
            resp = s.recv(256)
            s.close()
            if resp.startswith(b"HTTP/") and b"200" in resp.split(b"\r\n", 1)[0]:
                return True
        except Exception:
            pass
    return False


def _probe_socks5(port):
    for host, target_port in [("1.1.1.1", 443), ("rutube.ru", 443)]:
        try:
            s = _socks5_connect("127.0.0.1", port, host, target_port, timeout=1.5)
            s.close()
            return True
        except Exception:
            pass
    return False


class SocksBridge:
    def __init__(self, socks_port, listen_port=18080):
        self.socks_port = socks_port
        self.listen_port = listen_port
        self.sock = None
        self.thread = None
        self.stop_event = threading.Event()

    def start(self):
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", self.listen_port))
        self.sock.listen(50)
        self.sock.settimeout(0.5)
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.thread.start()

    def _loop(self):
        while not self.stop_event.is_set():
            try:
                client, _ = self.sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._handle, args=(client,), daemon=True).start()

    def _handle(self, client):
        upstream = None
        try:
            client.settimeout(15)
            data = b""
            while b"\r\n\r\n" not in data and len(data) < 8192:
                chunk = client.recv(1024)
                if not chunk:
                    return
                data += chunk
            first_line = data.split(b"\r\n", 1)[0].decode("utf-8", errors="ignore")
            parts = first_line.split()
            if len(parts) < 2 or parts[0].upper() != "CONNECT":
                client.sendall(b"HTTP/1.1 405 Method Not Allowed\r\n\r\n")
                return
            hostport = parts[1]
            if hostport.startswith("["):
                host, port_s = hostport[1:].split("]:", 1)
            else:
                host, port_s = hostport.rsplit(":", 1)
            port = int(port_s)
            upstream = _socks5_connect("127.0.0.1", self.socks_port, host, port, timeout=10)
            client.sendall(b"HTTP/1.1 200 Connection Established\r\n\r\n")

            client.setblocking(False)
            upstream.setblocking(False)
            sockets = [client, upstream]
            last_active = time.time()
            while True:
                r, _, _ = select.select(sockets, [], [], 1.0)
                if not r:
                    if time.time() - last_active > 120:
                        break
                    continue
                last_active = time.time()
                for s in r:
                    other = upstream if s is client else client
                    try:
                        buf = s.recv(65536)
                    except BlockingIOError:
                        continue
                    if not buf:
                        return
                    other.setblocking(True)
                    try:
                        other.sendall(buf)
                    finally:
                        other.setblocking(False)
        except Exception:
            pass
        finally:
            try:
                client.close()
            except Exception:
                pass
            try:
                if upstream:
                    upstream.close()
            except Exception:
                pass


PROXY_LAST_CHECK = 0.0
SOCKS_BRIDGE_INSTANCE = None


def apply_proxy_env(proxy_url):
    keys = ("HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "http_proxy", "https_proxy", "all_proxy")
    if not proxy_url:
        for k in keys:
            os.environ.pop(k, None)
        return
    for k in keys:
        os.environ[k] = proxy_url


def _is_port_open(port, timeout=0.15):
    if not port:
        return False
    try:
        with socket.create_connection(("127.0.0.1", int(port)), timeout=timeout):
            return True
    except Exception:
        return False


def detect_local_proxy(force=False):
    global PROXY_URL, PROXY_SOCKS, PROXY_HTTP_LOCAL, PROXY_LAST_CHECK, SOCKS_BRIDGE_INSTANCE
    with PROXY_LOCK:
        now = time.time()
        # Если прокси уже найден — проверяем, открыт ли ещё порт VPN
        if PROXY_URL and not force:
            check_port = PROXY_SOCKS or PROXY_HTTP_LOCAL
            if now - PROXY_LAST_CHECK < 2.0 or _is_port_open(check_port):
                PROXY_LAST_CHECK = now
                return PROXY_URL
            print(f"[PROXY] VPN порт {check_port} закрыт, сбрасываем прокси", flush=True)
            PROXY_URL = None
            PROXY_SOCKS = None
            PROXY_HTTP_LOCAL = None
            apply_proxy_env(None)

        # Если недавно проверяли и VPN не было — не тормозим каждый запрос чаще чем раз в 2 сек
        if not force and not PROXY_URL and (now - PROXY_LAST_CHECK < 2.0):
            return None
        PROXY_LAST_CHECK = now

        for port in PROXY_PORTS:
            if _probe_http_connect(port):
                PROXY_URL = f"http://127.0.0.1:{port}"
                PROXY_HTTP_LOCAL = port
                PROXY_SOCKS = None
                apply_proxy_env(PROXY_URL)
                print(f"[PROXY] HTTP-прокси найден: {PROXY_URL}", flush=True)
                return PROXY_URL

        for port in PROXY_PORTS:
            if _probe_socks5(port):
                PROXY_SOCKS = port
                if SOCKS_BRIDGE_INSTANCE and SOCKS_BRIDGE_INSTANCE.socks_port == port and _is_port_open(SOCKS_BRIDGE_INSTANCE.listen_port):
                    PROXY_HTTP_LOCAL = SOCKS_BRIDGE_INSTANCE.listen_port
                    PROXY_URL = f"http://127.0.0.1:{PROXY_HTTP_LOCAL}"
                    apply_proxy_env(PROXY_URL)
                    return PROXY_URL
                for bridge_port in (18080, 18081, 18082):
                    try:
                        if SOCKS_BRIDGE_INSTANCE:
                            SOCKS_BRIDGE_INSTANCE.stop_event.set()
                        bridge = SocksBridge(port, listen_port=bridge_port)
                        bridge.start()
                        SOCKS_BRIDGE_INSTANCE = bridge
                        PROXY_HTTP_LOCAL = bridge_port
                        PROXY_URL = f"http://127.0.0.1:{bridge_port}"
                        apply_proxy_env(PROXY_URL)
                        print(f"[PROXY] SOCKS5 {port} -> HTTP-мост {PROXY_URL}", flush=True)
                        return PROXY_URL
                    except Exception:
                        continue

        PROXY_URL = None
        PROXY_SOCKS = None
        PROXY_HTTP_LOCAL = None
        apply_proxy_env(None)
        return None


def get_ssl_context():
    try:
        if os.environ.get("SSL_CERT_FILE"):
            return ssl.create_default_context(cafile=os.environ.get("SSL_CERT_FILE"))
    except Exception:
        pass
    return None


def urlopen_req(req_or_url, timeout=6, headers=None):
    if isinstance(req_or_url, str):
        req = urllib.request.Request(req_or_url, headers=headers or {"User-Agent": UA})
    else:
        req = req_or_url

    ctx = get_ssl_context()

    if PROXY_URL:
        handlers = [
            urllib.request.ProxyHandler({"http": PROXY_URL, "https": PROXY_URL}),
        ]
        if ctx:
            handlers.append(urllib.request.HTTPSHandler(context=ctx))
        opener = urllib.request.build_opener(*handlers)
        return opener.open(req, timeout=timeout)

    kwargs = {"timeout": timeout}
    if ctx:
        kwargs["context"] = ctx
    return urllib.request.urlopen(req, **kwargs)


def set_progress(video_id, status, percent=0, message="", duration=None):
    with PROGRESS_LOCK:
        prev = PROGRESS.get(str(video_id), {})
        PROGRESS[str(video_id)] = {
            "status": status,
            "percent": max(0, min(100, int(percent))),
            "message": message,
            "duration": duration if duration is not None else prev.get("duration", 0),
            "ts": time.time(),
        }


def get_progress(video_id):
    with PROGRESS_LOCK:
        st = PROGRESS.get(str(video_id))
        return dict(st) if st else None


def safe_remove(path):
    try:
        if path and os.path.exists(path):
            os.remove(path)
    except OSError:
        pass


def touch_file(path):
    try:
        os.utime(path, None)
    except OSError:
        pass


def find_cached(video_id):
    for ext, mime in MIME.items():
        path = os.path.join(CACHE_DIR, f"{video_id}.{ext}")
        if os.path.exists(path) and os.path.getsize(path) > 10000:
            return path, mime
    return None, None


def list_cache_files():
    files = []
    if not os.path.isdir(CACHE_DIR):
        return files
    for name in os.listdir(CACHE_DIR):
        ext = name.rsplit(".", 1)[-1].lower()
        if ext not in MIME:
            continue
        p = os.path.join(CACHE_DIR, name)
        try:
            st = os.stat(p)
            files.append((st.st_mtime, st.st_size, p))
        except OSError:
            pass
    return files


def cleanup_cache(exclude_path=None):
    now = time.time()
    protected = set()
    with PROGRESS_LOCK:
        for vid, st in PROGRESS.items():
            if st.get("status") in ("queued", "downloading"):
                protected.add(vid)
    with PRECACHE_LOCK:
        protected.update(PRECACHE_PENDING)
    with CACHE_GUARD:
        files = list_cache_files()
        total = sum(size for _, size, _ in files)
        count = len(files)
        files.sort(key=lambda x: x[0])
        for mtime, size, path in files:
            if count <= MAX_CACHE_FILES and total <= MAX_CACHE_BYTES:
                break
            if exclude_path and os.path.abspath(path) == os.path.abspath(exclude_path):
                continue
            if now - mtime < MIN_DELETE_AGE_SEC:
                continue
            vid = os.path.splitext(os.path.basename(path))[0]
            if vid in protected:
                continue
            try:
                os.remove(path)
                print(f"[CACHE] удалён {os.path.basename(path)}", flush=True)
                count -= 1
                total -= size
            except OSError:
                pass


def base_yt_opts():
    detect_local_proxy()
    opts = {
        "quiet": True,
        "no_warnings": True,
        "noplaylist": True,
        "nocheckcertificate": True,
        "socket_timeout": 10,
        "retries": 0,
        "extractor_retries": 0,
        "geo_bypass": True,
        "http_headers": {"User-Agent": UA},
        "extractor_args": {
            "youtube": {
                "player_client": ["android_vr", "tv_simply", "ios"],
            }
        },
    }
    if PROXY_URL:
        opts["proxy"] = PROXY_URL
    return opts


def extract_youtube_id(text):
    m = re.search(r"(?:v=|youtu\.be/|shorts/|embed/)([A-Za-z0-9_-]{11})", text)
    if m:
        return m.group(1)
    if re.fullmatch(r"[A-Za-z0-9_-]{11}", text):
        return text
    return None


def _parse_duration_text(s):
    if not s:
        return None
    s = str(s).strip()
    parts = s.split(":")
    try:
        nums = [int(p) for p in parts]
    except ValueError:
        return None
    if len(nums) == 2:
        return nums[0] * 60 + nums[1]
    if len(nums) == 3:
        return nums[0] * 3600 + nums[1] * 60 + nums[2]
    return None


def _innertube_search_raw(query, limit=8, client_name="WEB", client_version="2.20240101.00.00"):
    body = {
        "context": {
            "client": {
                "clientName": client_name,
                "clientVersion": client_version,
                "hl": "ru",
                "gl": "RU",
            }
        },
        "query": query,
    }
    data = json.dumps(body).encode("utf-8")
    url = f"https://www.youtube.com/youtubei/v1/search?key={INNERTUBE_KEY}&prettyPrint=false"
    req = urllib.request.Request(
        url,
        data=data,
        method="POST",
        headers={
            "User-Agent": UA,
            "Content-Type": "application/json",
            "Accept": "application/json",
            "Origin": "https://www.youtube.com",
            "Referer": "https://www.youtube.com/",
        },
    )
    with urlopen_req(req, timeout=8) as resp:
        raw = resp.read().decode("utf-8", errors="ignore")
    obj = json.loads(raw)

    found = []

    def walk(x):
        if isinstance(x, dict):
            vr = x.get("videoRenderer")
            if isinstance(vr, dict):
                found.append(vr)
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)

    walk(obj)

    out = []
    seen = set()
    for vr in found:
        vid = vr.get("videoId")
        if not vid or vid in seen:
            continue
        seen.add(vid)

        title = ""
        t = vr.get("title") or {}
        if isinstance(t, dict):
            runs = t.get("runs")
            if isinstance(runs, list) and runs:
                title = runs[0].get("text") or ""
            else:
                title = t.get("simpleText") or ""
        if not title:
            title = "Unknown"

        owner = ""
        for k in ("ownerText", "longBylineText"):
            o = vr.get(k) or {}
            if isinstance(o, dict):
                runs = o.get("runs")
                if isinstance(runs, list) and runs:
                    owner = runs[0].get("text") or ""
                    if owner:
                        break
        if owner and owner not in title:
            title = f"{owner} — {title}"

        dur = None
        lt = vr.get("lengthText") or {}
        if isinstance(lt, dict):
            s = lt.get("simpleText")
            if s:
                dur = _parse_duration_text(s)

        out.append({
            "video_id": str(vid),
            "title": title.strip(),
            "duration": dur,
        })
        if len(out) >= limit:
            break
    return out


def search_tracks_youtube_innertube(query, limit=8):
    errors = []
    clients = [
        ("WEB", "2.20240101.00.00"),
        ("MWEB", "2.20240101.00.00"),
        ("ANDROID", "19.09.37"),
    ]
    for client_name, client_version in clients:
        try:
            res = _innertube_search_raw(query, limit, client_name, client_version)
            if res:
                return res
            errors.append(f"{client_name}: пусто")
        except Exception as e:
            errors.append(f"{client_name}: {str(e)[:120]}")
    raise RuntimeError("; ".join(errors) if errors else "Innertube: пустой результат")


def search_tracks_youtube(query, limit=8):
    errors = []
    try:
        res = search_tracks_youtube_innertube(query, limit)
        if res:
            return res
    except Exception as e:
        errors.append("innertube: " + str(e)[:160])

    try:
        opts = base_yt_opts()
        opts.pop("extractor_args", None)
        opts.update({
            "extract_flat": True,
            "skip_download": True,
            "playlistend": limit,
            "ignore_no_formats_error": True,
        })
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(f"ytsearch{limit}:{query}", download=False)
        out = []
        for e in (info.get("entries") or []):
            if not e or not e.get("id"):
                continue
            title = (e.get("title") or "Unknown").strip()
            uploader = e.get("uploader") or e.get("channel")
            if uploader and uploader not in title:
                title = f"{uploader} — {title}"
            out.append({
                "video_id": str(e["id"]),
                "title": title,
                "duration": e.get("duration"),
            })
            if len(out) >= limit:
                break
        if out:
            return out
        errors.append("yt-dlp: пустой результат")
    except Exception as e:
        errors.append("yt-dlp: " + str(e)[:160])

    raise RuntimeError("; ".join(errors) if errors else "Поиск YouTube не удался")

def get_sc_client_id(force=False):
    global SC_CLIENT_ID
    with SC_CLIENT_LOCK:
        if SC_CLIENT_ID and not force:
            return SC_CLIENT_ID
        sc_host = "sound" + "cloud" + ".com"
        req = urllib.request.Request(f"https://{sc_host}/", headers={"User-Agent": UA})
        with urlopen_req(req, timeout=8) as resp:
            html = resp.read().decode("utf-8", errors="ignore")
        scripts = re.findall(r'src="(https://a-v2\.sndcdn\.com/assets/[^"]+\.js)"', html)
        for js_url in reversed(scripts[-6:]):
            try:
                r_js = urllib.request.Request(js_url, headers={"User-Agent": UA})
                with urlopen_req(r_js, timeout=6) as resp_js:
                    js_text = resp_js.read().decode("utf-8", errors="ignore")
                m = re.search(r'client_id\s*:\s*"([a-zA-Z0-9]{32})"', js_text)
                if m:
                    SC_CLIENT_ID = m.group(1)
                    return SC_CLIENT_ID
            except Exception:
                continue
        raise RuntimeError("SoundCloud client_id не найден")

def search_tracks_soundcloud_direct(query, limit=8):
    cid = get_sc_client_id()
    qs = urllib.parse.urlencode({
        "q": query,
        "client_id": cid,
        "limit": limit,
        "offset": 0,
        "linked_partitioning": 1,
    })
    url = "https://api-v2.soundcloud.com/search/tracks?" + qs
    req = urllib.request.Request(
        url,
        headers={"User-Agent": UA, "Accept": "application/json"},
    )
    with urlopen_req(req, timeout=8) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="ignore"))
    out = []
    for item in (data.get("collection") or []):
        permalink = item.get("permalink_url")
        if not permalink:
            continue
        title = (item.get("title") or "Unknown").strip()
        user = (item.get("user") or {}).get("username")
        if user and user not in title:
            title = f"{user} — {title}"
        dur_ms = item.get("duration")
        dur = (dur_ms / 1000.0) if isinstance(dur_ms, (int, float)) and dur_ms > 0 else None
        out.append({
            "video_id": encode_sc_id(permalink),
            "title": title,
            "duration": dur,
        })
        if len(out) >= limit:
            break
    if not out:
        raise RuntimeError("пустой результат")
    return out


def search_tracks_soundcloud(query, limit=8):
    return search_tracks_soundcloud_direct(query, limit)


def search_tracks_rutube(query, limit=8):
    url = (
        "https://rutube.ru/api/search/video/"
        f"?query={urllib.parse.quote(query)}&limit={limit}"
    )
    req = urllib.request.Request(
        url,
        headers={"User-Agent": UA, "Accept": "application/json", "Referer": "https://rutube.ru/"},
    )
    with urlopen_req(req, timeout=6) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="ignore"))
    results = data.get("results") or data.get("video") or []
    out = []
    for v in results:
        vid = v.get("id")
        if not vid:
            continue
        out.append({
            "video_id": encode_rt_id(vid),
            "title": (v.get("title") or "Unknown").strip(),
            "duration": v.get("duration"),
        })
        if len(out) >= limit:
            break
    return out


def search_tracks_invidious(query, limit=8):
    instances = [
        "https://inv.nadeko.net",
        "https://invidious.nerdvpn.de",
        "https://yewtu.be",
        "https://invidious.f5.si",
        "https://iv.melmac.space",
    ]

    def fetch_instance(base):
        url = f"{base}/api/v1/search?q={urllib.parse.quote(query)}&type=video&page=1"
        req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
        with urlopen_req(req, timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="ignore"))
        if not isinstance(data, list):
            return []
        out = []
        for item in data:
            if item.get("type") != "video" or not item.get("videoId"):
                continue
            title = item.get("title", "Unknown")
            author = item.get("author")
            if author and author not in title:
                title = f"{author} — {title}"
            out.append({
                "video_id": item["videoId"],
                "title": title,
                "duration": item.get("lengthSeconds"),
            })
            if len(out) >= limit:
                break
        return out

    ex = ThreadPoolExecutor(max_workers=3)
    futs = {ex.submit(fetch_instance, base): base for base in instances}
    deadline = time.time() + 5.0
    last_err = None
    try:
        while futs and time.time() < deadline:
            done, _ = wait(list(futs.keys()), timeout=max(0.1, deadline - time.time()), return_when=FIRST_COMPLETED)
            for fut in done:
                futs.pop(fut, None)
                try:
                    res = fut.result()
                    if res:
                        ex.shutdown(wait=False, cancel_futures=True)
                        return res
                except Exception as e:
                    last_err = str(e)
        if last_err:
            raise RuntimeError(last_err[:120])
        raise RuntimeError("пустой результат")
    finally:
        ex.shutdown(wait=False, cancel_futures=True)


def diag_network():
    detect_local_proxy()
    last_err = next((j.error for j in reversed(list(JOBS.values())) if j.error), None)
    res = {
        "last_job_error": last_err,
        "proxy_url": PROXY_URL,
        "socks_port": PROXY_SOCKS,
        "http_proxy_port": PROXY_HTTP_LOCAL,
        "ip": None,
        "ip_error": None,
        "https_youtube": None,
        "tcp": {},
    }
    try:
        from yt_dlp.version import __version__ as _ytv
        res["yt_dlp_version"] = _ytv
    except Exception as e:
        res["yt_dlp_version"] = f"err: {e}"

    try:
        req = urllib.request.Request("https://api.ipify.org?format=json", headers={"User-Agent": UA})
        with urlopen_req(req, timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="ignore"))
            res["ip"] = data.get("ip")
    except Exception as e:
        res["ip_error"] = str(e)

    try:
        req = urllib.request.Request("https://www.youtube.com/robots.txt", headers={"User-Agent": UA})
        with urlopen_req(req, timeout=8) as resp:
            res["https_youtube"] = {"ok": True, "status": resp.status}
    except Exception as e:
        res["https_youtube"] = {"ok": False, "error": str(e)[:160]}

    for host, port in [
        ("www.youtube.com", 443),
        ("api-v2.soundcloud.com", 443),
        ("rutube.ru", 443),
    ]:
        t0 = time.time()
        try:
            with socket.create_connection((host, port), timeout=4):
                res["tcp"][host] = {"ok": True, "ms": int((time.time() - t0) * 1000)}
        except Exception as e:
            res["tcp"][host] = {"ok": False, "error": str(e), "ms": int((time.time() - t0) * 1000)}

    def _test_innertube():
        t0 = time.time()
        try:
            r = search_tracks_youtube_innertube("test", 1)
            return {"ok": True, "count": len(r), "ms": int((time.time() - t0) * 1000)}
        except Exception as e:
            return {"ok": False, "error": str(e)[:300], "ms": int((time.time() - t0) * 1000)}

    def _test_ytdlp_search():
        t0 = time.time()
        try:
            opts = base_yt_opts()
            opts.pop("extractor_args", None)
            opts.update({
                "extract_flat": True,
                "skip_download": True,
                "playlistend": 1,
                "ignore_no_formats_error": True,
            })
            with yt_dlp.YoutubeDL(opts) as ydl:
                info = ydl.extract_info("ytsearch1:test", download=False)
            entries = info.get("entries") or []
            return {
                "ok": bool(entries),
                "count": len(entries),
                "ms": int((time.time() - t0) * 1000),
                "error": None if entries else "пустой результат",
            }
        except Exception as e:
            return {"ok": False, "error": str(e)[:300], "ms": int((time.time() - t0) * 1000)}

    def _test_sc_direct():
        t0 = time.time()
        try:
            r = search_tracks_soundcloud_direct("test", 1)
            return {"ok": True, "count": len(r), "ms": int((time.time() - t0) * 1000)}
        except Exception as e:
            return {"ok": False, "error": str(e)[:300], "ms": int((time.time() - t0) * 1000)}

    def _test_https(url):
        t0 = time.time()
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA})
            with urlopen_req(req, timeout=8) as resp:
                return {"ok": True, "status": resp.status, "ms": int((time.time() - t0) * 1000)}
        except Exception as e:
            return {"ok": False, "error": str(e)[:300], "ms": int((time.time() - t0) * 1000)}

    tests = {
        "innertube_search": _test_innertube,
        "ytdlp_search": _test_ytdlp_search,
        "soundcloud_direct": _test_sc_direct,
        "https_soundcloud": lambda: _test_https("https://soundcloud.com/"),
    }
    ex = ThreadPoolExecutor(max_workers=4)
    futs = {ex.submit(fn): name for name, fn in tests.items()}
    deadline = time.time() + 12.0
    try:
        while futs and time.time() < deadline:
            done, _ = wait(list(futs.keys()), timeout=max(0.1, deadline - time.time()), return_when=FIRST_COMPLETED)
            for fut in done:
                name = futs.pop(fut)
                try:
                    res[name] = fut.result()
                except Exception as e:
                    res[name] = {"ok": False, "error": str(e)[:300]}
        for fut, name in list(futs.items()):
            fut.cancel()
            res[name] = {"ok": False, "error": "timeout"}
    finally:
        ex.shutdown(wait=False, cancel_futures=True)
    return res


def debug_search_all(query, limit=5):
    detect_local_proxy()
    tests = [
        ("YouTube", search_tracks_youtube),
        ("SoundCloud", search_tracks_soundcloud),
        ("Invidious", search_tracks_invidious),
        ("Rutube", search_tracks_rutube),
    ]
    out = {"query": query, "proxy": PROXY_URL, "sources": {}}
    try:
        from yt_dlp.version import __version__ as _ytv
        out["yt_dlp_version"] = _ytv
    except Exception:
        pass
    ex = ThreadPoolExecutor(max_workers=4)
    futs = {}
    t0_all = time.time()
    for name, fn in tests:
        t0 = time.time()
        futs[ex.submit(fn, query, limit)] = (name, t0)

    deadline = time.time() + 14.0
    try:
        while futs and time.time() < deadline:
            done, _ = wait(list(futs.keys()), timeout=max(0.1, deadline - time.time()), return_when=FIRST_COMPLETED)
            for fut in done:
                name, t0 = futs.pop(fut)
                ms = int((time.time() - t0) * 1000)
                try:
                    res = fut.result()
                    out["sources"][name] = {
                        "ok": True,
                        "count": len(res),
                        "ms": ms,
                        "sample": res[:2],
                    }
                except Exception as e:
                    out["sources"][name] = {
                        "ok": False,
                        "error": str(e)[:300],
                        "ms": ms,
                    }
        for fut, (name, t0) in list(futs.items()):
            fut.cancel()
            out["sources"][name] = {
                "ok": False,
                "error": "timeout",
                "ms": int((time.time() - t0) * 1000),
            }
    finally:
        ex.shutdown(wait=False, cancel_futures=True)
    out["total_ms"] = int((time.time() - t0_all) * 1000)
    return out


def tag_tracks(tracks, source, note=""):
    for t in tracks:
        t["source"] = source
        if note:
            t["source_note"] = note
    return tracks

def encode_mp3_id(url):
    return "mp3_" + base64.urlsafe_b64encode(url.encode("utf-8")).decode("ascii").rstrip("=")

def decode_mp3_id(video_id):
    vid = str(video_id)
    if not vid.startswith("mp3_"):
        return None
    raw = vid[4:]
    pad = "=" * ((4 - len(raw) % 4) % 4)
    try:
        return base64.urlsafe_b64decode(raw + pad).decode("utf-8")
    except Exception:
        return None

def search_tracks_mp3(query, limit=8):
    host = "rus." + "hitmotop" + ".com"
    qs = urllib.parse.urlencode({"q": query})
    url = f"https://{host}/search?{qs}"
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Referer": f"https://{host}/"})
    with urlopen_req(req, timeout=8) as resp:
        html = resp.read().decode("utf-8", errors="ignore")
    out = []
    for block in re.findall(r'<li[^>]+class="[^"]*tracks__item[^"]*"[^>]*>(.*?)</li>', html, re.S):
        m_meta = re.search(r"data-musmeta='([^']+)'", block)
        mp3_url, title = None, None
        if m_meta:
            try:
                meta = json.loads(m_meta.group(1))
                mp3_url = meta.get("url")
                a, t = (meta.get("artist") or "").strip(), (meta.get("title") or "").strip()
                title = f"{a} — {t}" if a and t else (t or a)
            except Exception:
                pass
        if not mp3_url:
            mh = re.search(r'href="(https?://[^"]+\.mp3)"', block)
            if mh:
                mp3_url = mh.group(1)
        if not mp3_url:
            continue
        out.append({"video_id": encode_mp3_id(mp3_url), "title": title or "Track", "duration": None})
        if len(out) >= limit:
            break
    if not out:
        raise RuntimeError("MP3: пустой результат")
    return out

def search_tracks(query, limit=8, source="auto"):
    limit = max(1, min(20, int(limit)))
    source = (source or "auto").strip().lower()
    detect_local_proxy()

    if source == "mp3":
        return tag_tracks(search_tracks_mp3(query, limit), "MP3")
    if source == "youtube":
        return tag_tracks(search_tracks_youtube(query, limit), "YouTube")
    if source == "soundcloud":
        return tag_tracks(search_tracks_soundcloud(query, limit), "SoundCloud")
    if source == "rutube":
        return tag_tracks(search_tracks_rutube(query, limit), "Rutube")

    vid = extract_youtube_id(query)
    if vid:
        opts = base_yt_opts()
        opts["skip_download"] = True
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(f"https://www.youtube.com/watch?v={vid}", download=False)
        title = info.get("title") or vid
        uploader = info.get("uploader") or info.get("channel")
        if uploader and uploader not in title:
            title = f"{uploader} — {title}"
        return tag_tracks([{
            "video_id": vid,
            "title": title,
            "duration": info.get("duration"),
        }], "YouTube")

    preferred = [
        ("Rutube", search_tracks_rutube),
        ("YouTube", search_tracks_youtube),
        ("SoundCloud", search_tracks_soundcloud),
    ]
    errors = []
    ex = ThreadPoolExecutor(max_workers=4)
    pref_futs = {ex.submit(fn, query, limit): name for name, fn in preferred}
    rt_fut = ex.submit(search_tracks_rutube, query, limit)
    deadline_pref = time.time() + 14.0
    try:
        while pref_futs and time.time() < deadline_pref:
            done, _ = wait(list(pref_futs.keys()), timeout=max(0.1, deadline_pref - time.time()), return_when=FIRST_COMPLETED)
            for fut in done:
                name = pref_futs.pop(fut)
                try:
                    res = fut.result()
                    if res:
                        ex.shutdown(wait=False, cancel_futures=True)
                        return tag_tracks(res, name)
                    errors.append(f"{name}: пусто")
                except Exception as e:
                    errors.append(f"{name}: {str(e)[:120]}")

        rt_deadline = time.time() + 2.0
        while not rt_fut.done() and time.time() < rt_deadline:
            time.sleep(0.05)
        if rt_fut.done():
            try:
                rt_res = rt_fut.result()
                if rt_res:
                    ex.shutdown(wait=False, cancel_futures=True)
                    note = "; ".join(errors)[:240]
                    return tag_tracks(rt_res, "Rutube", note)
            except Exception as e:
                errors.append(f"Rutube: {str(e)[:120]}")

        for fut, name in list(pref_futs.items()):
            fut.cancel()
            errors.append(f"{name}: таймаут")
    finally:
        ex.shutdown(wait=False, cancel_futures=True)

    raise RuntimeError("; ".join(errors) if errors else "Поиск не удался")


def _innertube_player_raw(video_id, client_name="WEB", client_version="2.20240101.00.00", android_sdk_version=30):
    body = {
        "context": {
            "client": {
                "clientName": client_name,
                "clientVersion": client_version,
                "hl": "ru",
                "gl": "RU",
            }
        },
        "videoId": str(video_id),
    }
    if client_name == "ANDROID":
        body["context"]["client"]["androidSdkVersion"] = android_sdk_version
    data = json.dumps(body).encode("utf-8")
    url = f"https://www.youtube.com/youtubei/v1/player?key={INNERTUBE_KEY}&prettyPrint=false"
    ua_val = UA if client_name == "WEB" else ("com.google.android.youtube/19.09.37 (Linux; U; Android 11) (gzip)" if client_name == "ANDROID" else "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1")
    req = urllib.request.Request(
        url,
        data=data,
        method="POST",
        headers={
            "User-Agent": ua_val,
            "Content-Type": "application/json",
            "Accept": "application/json",
            "Origin": "https://www.youtube.com",
            "Referer": "https://www.youtube.com/",
        },
    )
    with urlopen_req(req, timeout=8) as resp:
        raw = resp.read().decode("utf-8", errors="ignore")
    return json.loads(raw)


def resolve_media_info_innertube(video_id, exclude_urls=None):
    clients = [
        ("ANDROID_VR", "1.56.21", 32, "com.google.android.apps.youtube.vr.oculus/1.56.21 (Linux; U; Android 12L; eureka-user Build/SQ3A.220605.009.A1) gzip"),
        ("TVHTML5_SIMPLY_EMBEDDED_PLAYER", "2.0", 0, "Mozilla/5.0 (SMART-TV; Linux; Tizen 5.0) AppleWebKit/537.36 (KHTML, like Gecko) SamsungBrowser/2.2 Chrome/63.0.3239.84 TV Safari/537.36"),
        ("IOS", "19.29.1", 0, "com.google.ios.youtube/19.29.1 (iPhone16,2; U; CPU iOS 17_5_1 like Mac OS X;)"),
    ]
    url = f"https://youtube.com{INNERTUBE_KEY}&prettyPrint=false"
    last_err = ""
    for client_name, client_version, client_id_num, client_ua in clients:
        try:
            body_dict = {
                "context": {
                    "client": {
                        "clientName": client_name,
                        "clientVersion": client_version,
                        "hl": "ru",
                        "gl": "RU",
                    }
                },
                "videoId": str(video_id),
            }
            if "ANDROID" in client_name:
                body_dict["context"]["client"]["androidSdkVersion"] = 30
            req = urllib.request.Request(
                url,
                data=json.dumps(body_dict).encode("utf-8"),
                method="POST",
                headers={
                    "User-Agent": client_ua,
                    "Content-Type": "application/json",
                    "X-YouTube-Client-Name": client_id_num,
                    "X-YouTube-Client-Version": client_version,
                },
            )
            with urlopen_req(req, timeout=8) as resp:
                obj = json.loads(resp.read().decode("utf-8", errors="ignore"))

            playability = (obj.get("playabilityStatus") or {}).get("status")
            if playability and playability != "OK":
                last_err = f"{client_name}: {playability}"
                continue

            sd = obj.get("streamingData") or {}
            adaptive_formats = (sd.get("adaptiveFormats") or []) + (sd.get("formats") or [])
            candidates = []
            for f in adaptive_formats:
                f_url = f.get("url")
                if not f_url or f_url in (exclude_urls or []):
                    continue
                mime = (f.get("mimeType") or "").lower()
                if "audio/" not in mime and "mp4" not in mime:
                    continue
                is_audio = "audio/" in mime
                ext = "m4a" if "mp4" in mime else ("webm" if "webm" in mime else "m4a")
                candidates.append({
                    "url": f_url,
                    "protocol": "https",
                    "acodec": "aac" if "mp4" in mime else "opus",
                    "vcodec": "none" if is_audio else "avc1",
                    "ext": ext,
                    "height": 9999,
                    "filesize": int(f.get("contentLength") or f.get("bitrate") or 0),
                    "tbr": int(f.get("bitrate") or 0),
                    "is_audio_only": is_audio,
                    "http_headers": {"User-Agent": client_ua},
                })
            if candidates:
                candidates.sort(key=lambda c: (0 if c["is_audio_only"] else 1, 0 if c["ext"] == "m4a" else 1, c["tbr"]))
                chosen = candidates[0]
                vd = obj.get("videoDetails") or {}
                chosen["duration"] = int(vd.get("lengthSeconds") or 0)
                return chosen
            last_err = f"{client_name}: нет прямых url"
        except Exception as e:
            last_err = f"{client_name}: {str(e)[:100]}"
    if last_err:
        print(f"[INNERTUBE_PLAYER] {last_err}", flush=True)
    return None



def resolve_media_info(video_id, exclude_urls=None):
    detect_local_proxy()
    vid = str(video_id)
    sc_url = decode_sc_id(vid)
    if not sc_url and not is_rt_id(vid):
        # 1. Сначала пробуем Innertube player API без yt-dlp
        try:
            res = resolve_media_info_innertube(vid, exclude_urls)
            if res:
                return res
        except Exception:
            pass

    if sc_url:
        target_url = sc_url
    elif is_rt_id(vid):
        target_url = f"https://rutube.ru/video/{vid[3:]}/"
    else:
        target_url = f"https://www.youtube.com/watch?v={vid}"

    opts = base_yt_opts()
    opts["skip_download"] = True
    try:
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(target_url, download=False)
    except Exception as e:
        raise RuntimeError(f"yt-dlp: {str(e)[:200]}")

    if not info:
        return None

    formats = info.get("formats") or []
    candidates = []
    for f in formats:
        url = f.get("url")
        if not url or url in (exclude_urls or []):
            continue
        acodec = (f.get("acodec") or "none").lower()
        if acodec == "none":
            continue
        vcodec = (f.get("vcodec") or "none").lower()
        ext = (f.get("ext") or "mp4").lower()
        headers = f.get("http_headers") or info.get("http_headers") or {"User-Agent": UA}
        candidates.append({
            "url": url,
            "protocol": f.get("protocol") or "",
            "acodec": acodec,
            "vcodec": vcodec,
            "ext": ext,
            "height": f.get("height") or 9999,
            "filesize": f.get("filesize") or f.get("filesize_approx") or 0,
            "tbr": f.get("tbr") or 0,
            "is_audio_only": (vcodec == "none"),
            "http_headers": headers,
        })

    if not candidates and info.get("url") and info["url"] not in (exclude_urls or []):
        acodec = (info.get("acodec") or "none").lower()
        vcodec = (info.get("vcodec") or "none").lower()
        candidates.append({
            "url": info["url"],
            "protocol": info.get("protocol") or "",
            "acodec": acodec,
            "vcodec": vcodec,
            "ext": (info.get("ext") or "mp4").lower(),
            "height": info.get("height") or 9999,
            "filesize": info.get("filesize") or 0,
            "tbr": info.get("tbr") or 0,
            "is_audio_only": (vcodec == "none"),
            "http_headers": info.get("http_headers") or {"User-Agent": UA},
        })
    if not candidates:
        return None

    def sort_key(c):
        ext_rank = 0 if c["ext"] in ("m4a", "mp3") else (1 if "mp4" in c["ext"] else 2)
        codec_rank = 0 if ("mp4a" in c["acodec"] or "aac" in c["acodec"] or "mp3" in c["acodec"]) else (1 if "opus" in c["acodec"] else 2)
        fs = c["filesize"] if c["filesize"] else 10 ** 12
        return (0 if c["is_audio_only"] else 1, codec_rank, ext_rank, c["height"], fs, c["tbr"])

    candidates.sort(key=sort_key)
    chosen = candidates[0]
    chosen["duration"] = info.get("duration") or 0
    return chosen


def build_ffmpeg_input_args(info):
    headers = info.get("http_headers") or {}
    args = ["-user_agent", headers.get("User-Agent") or UA]
    referer = headers.get("Referer")
    if referer:
        args += ["-referer", referer]
    extra = "".join(f"{k}: {v}\r\n" for k, v in headers.items() if k.lower() not in ("user-agent", "referer") and v)
    if extra:
        args += ["-headers", extra]
    if PROXY_URL:
        args += ["-http_proxy", PROXY_URL]
    return args


def run_ffmpeg(job, info, copy_audio=True):
    url = info["url"]
    headers = dict(info.get("http_headers") or {})
    headers.setdefault("User-Agent", UA)
    duration = info.get("duration") or 0

    acodec = (info.get("acodec") or "").lower()
    ext = (info.get("ext") or "").lower()
    can_copy = copy_audio and (ext == "m4a" or "mp4a" in acodec or "aac" in acodec) and "opus" not in acodec
    audio_args = ["-c:a", "copy"] if can_copy else ["-c:a", "aac", "-b:a", "128k", "-ac", "2", "-ar", "44100"]

    safe_remove(job.frag_path)

    with JOBS_LOCK:
        job.status = "downloading"
        job.percent = 0
    set_progress(job.video_id, "downloading", 0, duration=duration)
    with job.cond:
        job.cond.notify_all()

    proto = (info.get("protocol") or "").lower()
    hls_host = "manifest." + "googlevideo" + ".com"
    is_hls = ("m3u8" in proto) or (".m3u8" in url.lower()) or (hls_host in url.lower())

    # Вариант А: Если это HLS/m3u8 (Rutube или HLS-манифест YouTube) — ffmpeg сам собирает сегменты
    if is_hls:
        cmd = [
            FFMPEG_BIN or "ffmpeg",
            "-hide_banner", "-loglevel", "error",
            "-tls_verify", "0",
            *build_ffmpeg_input_args(info),
            "-i", url, "-vn", "-sn", "-dn", *audio_args,
            "-movflags", "+faststart",
            "-f", "mp4", "-y", job.frag_path,
        ]
        r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, timeout=60)
        if r.returncode != 0 or not os.path.exists(job.frag_path) or os.path.getsize(job.frag_path) < 2000:
            err_msg = (r.stderr or "").strip()[:200] or f"ffmpeg hls rc={r.returncode}"
            raise RuntimeError(err_msg)
        job.percent = 98
        set_progress(job.video_id, "downloading", 98, duration=duration)
        with job.cond:
            job.cond.notify_all()
        return

    # Вариант Б: Обычный аудиопоток — скачиваем через Python (certifi + PROXY_URL), а ffmpeg пакует локально
    raw_tmp = job.frag_path + ".raw"
    safe_remove(raw_tmp)

    try:
        req = urllib.request.Request(url, headers=headers)
        with urlopen_req(req, timeout=25) as resp:
            total_len = int(resp.headers.get("Content-Length") or 0)
            downloaded = 0
            with open(raw_tmp, "wb") as out_f:
                while True:
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    out_f.write(chunk)
                    downloaded += len(chunk)
                    if total_len > 0:
                        pct = min(90, int(downloaded / total_len * 90))
                        if pct > job.percent:
                            job.percent = pct
                            set_progress(job.video_id, "downloading", pct, duration=duration)
                            with job.cond:
                                job.cond.notify_all()
    except Exception as e:
        safe_remove(raw_tmp)
        raise RuntimeError(f"HTTP download err: {str(e)[:180]}")

    if not os.path.exists(raw_tmp) or os.path.getsize(raw_tmp) < 2000:
        safe_remove(raw_tmp)
        raise RuntimeError("Скачан пустой файл")

    cmd = [
        FFMPEG_BIN or "ffmpeg",
        "-hide_banner", "-loglevel", "error",
        "-i", raw_tmp, "-vn", "-sn", "-dn", *audio_args,
        "-movflags", "+faststart",
        "-f", "mp4", "-y", job.frag_path,
    ]
    r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, timeout=60)
    safe_remove(raw_tmp)

    if r.returncode != 0 or not os.path.exists(job.frag_path) or os.path.getsize(job.frag_path) < 2000:
        err_msg = (r.stderr or "").strip()[:200] or f"ffmpeg rc={r.returncode}"
        raise RuntimeError(err_msg)

    job.percent = 98
    set_progress(job.video_id, "downloading", 98, duration=duration)
    with job.cond:
        job.cond.notify_all()

def run_job(job):
    video_id = job.video_id
    try:
        detect_local_proxy()
        set_progress(video_id, "queued", 0)
        with JOBS_LOCK:
            job.status = "downloading"
            job.percent = 5
        set_progress(video_id, "downloading", 5)

        vid = str(video_id)
        sc_url = decode_sc_id(vid)
        rt_host = "rutube" + ".ru"
        yt_host = "www.youtube" + ".com"

        if sc_url:
            target_url = sc_url
        elif is_rt_id(vid):
            target_url = f"https://{rt_host}/video/{vid[3:]}/"
        else:
            target_url = f"https://{yt_host}/watch?v={vid}"

        out_tmpl = os.path.join(CACHE_DIR, f"{vid}.%(ext)s")

        def progress_hook(d):
            if d.get("status") == "downloading":
                total = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
                dl = d.get("downloaded_bytes") or 0
                if total > 0:
                    pct = min(95, max(5, int(dl / total * 95)))
                    job.percent = pct
                    set_progress(vid, "downloading", pct)

        opts = base_yt_opts()
        opts.update({
            "format": "bestaudio[ext=m4a]/bestaudio[ext=mp3]/bestaudio/best[ext=mp4]/best",
            "outtmpl": out_tmpl,
            "nopart": True,
            "overwrites": True,
            "hls_prefer_native": True,
            "progress_hooks": [progress_hook],
            "ffmpeg_location": FFMPEG_BIN or "ffmpeg",
        })
        if is_rt_id(vid) or sc_url:
            opts.pop("extractor_args", None)

        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(target_url, download=True)
            job.duration = (info or {}).get("duration") or 0

        fp, _ = find_cached(vid)
        if not fp:
            raw_files = [
                os.path.join(CACHE_DIR, fn)
                for fn in os.listdir(CACHE_DIR)
                if fn.startswith(vid + ".") and not fn.endswith(".frag.m4a")
            ]
            if not raw_files:
                raise RuntimeError("yt-dlp не сохранил файл")
            src_file = raw_files[0]
            final_m4a = os.path.join(CACHE_DIR, f"{vid}.m4a")
            cmd = [
                FFMPEG_BIN or "ffmpeg", "-hide_banner", "-loglevel", "error", "-y",
                "-i", src_file, "-vn", "-c:a", "aac", "-b:a", "128k",
                "-movflags", "+faststart", final_m4a,
            ]
            subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=60)
            if src_file != final_m4a:
                safe_remove(src_file)
            fp, _ = find_cached(vid)

        if not fp:
            raise RuntimeError("Файл не найден после загрузки")

        job.final_path = fp
        with JOBS_LOCK:
            job.status = "done"
            job.percent = 100
            job.done = True
            job.error = None
            job.cond.notify_all()
        set_progress(vid, "done", 100, duration=job.duration)
        print(f"[JOB] готово {vid}: {fp}", flush=True)
    except Exception as e:
        traceback.print_exc()
        err_str = str(e)
        with JOBS_LOCK:
            job.status = "error"
            job.error = err_str
            job.done = True
            job.cond.notify_all()
        set_progress(video_id, "error", 0, err_str, duration=job.duration)

def get_or_start_job(video_id):
    video_id = str(video_id)
    with JOBS_LOCK:
        job = JOBS.get(video_id)
        if job and job.done and job.error:
            JOBS.pop(video_id, None)
            job = None
        if job:
            return job
        job = MediaJob(video_id)
        JOBS[video_id] = job
    t = threading.Thread(target=run_job, args=(job,), daemon=True)
    t.start()
    return job


def ensure_cached(video_id):
    video_id = str(video_id)
    fp, mime = find_cached(video_id)
    if fp:
        touch_file(fp)
        st = get_progress(video_id)
        if not st or st.get("status") != "downloading":
            set_progress(video_id, "done", 100)
        return fp, mime
    job = get_or_start_job(video_id)
    with job.cond:
        while not job.done:
            job.cond.wait(timeout=0.5)
    fp, mime = find_cached(video_id)
    if fp:
        touch_file(fp)
        set_progress(video_id, "done", 100, duration=job.duration)
        cleanup_cache(exclude_path=fp)
        return fp, mime
    raise RuntimeError(job.error or "Не удалось получить аудио")


def precache_ids(ids):
    seen = set()
    for raw in ids:
        vid = str(raw).strip()
        if not vid or vid in seen or not re.match(r"^[A-Za-z0-9_-]+$", vid):
            continue
        seen.add(vid)
        fp, _ = find_cached(vid)
        if fp:
            touch_file(fp)
            set_progress(vid, "done", 100)
            continue
        st = get_progress(vid)
        if st and st.get("status") in ("queued", "downloading"):
            continue
        with PRECACHE_LOCK:
            if vid in PRECACHE_PENDING:
                continue
            PRECACHE_PENDING.add(vid)
        set_progress(vid, "queued", 0)
        PRECACHE_QUEUE.put(vid)


def precache_worker():
    while True:
        vid = PRECACHE_QUEUE.get()
        try:
            ensure_cached(vid)
        except Exception as e:
            print(f"[PRECACHE] ошибка {vid}: {e}", flush=True)
        finally:
            with PRECACHE_LOCK:
                PRECACHE_PENDING.discard(vid)
            PRECACHE_QUEUE.task_done()


def acquire_wakelock():
    try:
        from jnius import autoclass
        PythonActivity = autoclass("org.kivy.android.PythonActivity")
        activity = PythonActivity.mActivity
        if activity is None:
            return None
        Context = autoclass("android.content.Context")
        PowerManager = autoclass("android.os.PowerManager")
        pm = activity.getSystemService(Context.POWER_SERVICE)
        wl = pm.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, "PocketAutoDJ::AudioLock")
        wl.setReferenceCounted(False)
        wl.acquire()
        print("[POWER] WakeLock acquired", flush=True)
        return wl
    except Exception as e:
        print("[POWER] WakeLock unavailable:", e, flush=True)
        return None


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        print("[HTTP]", fmt % args, flush=True)

    def send_cors(self):
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")

    def send_json(self, code, obj):
        data = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_cors()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_OPTIONS(self):
        self.send_response(204)
        self.send_cors()
        self.end_headers()

    def serve_file(self, path, mime):
        try:
            f = open(path, "rb")
        except OSError:
            self.send_error(404, "file not found")
            return
        with f:
            size = os.fstat(f.fileno()).st_size
            start = 0
            end = size - 1
            status = 200
            rng = self.headers.get("Range")
            if rng:
                m = re.match(r"bytes=(\d*)-(\d*)", rng)
                if m:
                    if m.group(1):
                        start = int(m.group(1))
                    if m.group(2):
                        end = int(m.group(2))
                    if start >= size:
                        self.send_response(416)
                        self.send_header("Content-Range", f"bytes */{size}")
                        self.end_headers()
                        return
                    status = 206
            length = end - start + 1
            self.send_response(status)
            self.send_cors()
            self.send_header("Content-Type", mime)
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Content-Length", str(length))
            if status == 206:
                self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
            self.end_headers()
            f.seek(start)
            remaining = length
            while remaining > 0:
                chunk = f.read(min(65536, remaining))
                if not chunk:
                    break
                try:
                    self.wfile.write(chunk)
                except (BrokenPipeError, ConnectionResetError):
                    break
                remaining -= len(chunk)

    def serve_progressive(self, job):
        frag = job.frag_path
        try:
            f = open(frag, "rb", buffering=0)
        except FileNotFoundError:
            fp, mime = find_cached(job.video_id)
            if fp:
                touch_file(fp)
                self.serve_file(fp, mime)
                return
            self.send_error(404, "audio not ready")
            return
        self.close_connection = True
        self.send_response(200)
        self.send_cors()
        self.send_header("Content-Type", "audio/mp4")
        self.send_header("Transfer-Encoding", "chunked")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Accept-Ranges", "none")
        self.send_header("Connection", "close")
        self.end_headers()
        pos = 0
        try:
            while True:
                try:
                    size = os.fstat(f.fileno()).st_size
                except OSError:
                    break
                if pos < size:
                    f.seek(pos)
                    while pos < size:
                        chunk = f.read(min(65536, size - pos))
                        if not chunk:
                            break
                        frame = f"{len(chunk):X}\r\n".encode() + chunk + b"\r\n"
                        self.wfile.write(frame)
                        self.wfile.flush()
                        pos += len(chunk)
                    try:
                        size = os.fstat(f.fileno()).st_size
                    except OSError:
                        break
                with JOBS_LOCK:
                    done = job.done
                    err = job.error
                if err and pos >= size:
                    break
                if done and pos >= size:
                    break
                time.sleep(0.05)
            try:
                self.wfile.write(b"0\r\n\r\n")
                self.wfile.flush()
            except Exception:
                pass
        except (BrokenPipeError, ConnectionResetError):
            pass
        finally:
            try:
                f.close()
            except Exception:
                pass

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        if path == "/ping":
            self.send_json(200, {"ok": True})
            return
        if path == "/diag":
            self.send_json(200, diag_network())
            return
        if path == "/debug_search":
            qs = urllib.parse.parse_qs(parsed.query)
            q = (qs.get("q") or [""])[0].strip()
            limit = int((qs.get("limit") or ["5"])[0])
            if not q:
                self.send_json(400, {"error": "missing q"})
                return
            try:
                res = debug_search_all(q, limit)
                self.send_json(200, res)
            except Exception as e:
                traceback.print_exc()
                self.send_json(500, {"error": str(e)})
            return
        if path == "/icon.svg":
            svg = (
                '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 512 512">'
                '<rect width="512" height="512" rx="96" fill="#121821"/>'
                '<text x="256" y="330" font-size="260" text-anchor="middle">🎧</text>'
                '</svg>'
            ).encode("utf-8")
            self.send_response(200)
            self.send_cors()
            self.send_header("Content-Type", "image/svg+xml")
            self.send_header("Content-Length", str(len(svg)))
            self.end_headers()
            self.wfile.write(svg)
            return
        if path in ("/", "/index.html"):
            fp = os.path.join(BASE_DIR, "index.html")
            if not os.path.exists(fp):
                self.send_error(404, "index.html not found")
                return
            with open(fp, "rb") as f:
                data = f.read()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if path == "/progress":
            qs = urllib.parse.parse_qs(parsed.query)
            ids_raw = qs.get("ids", [""])[0]
            ids = [x.strip() for x in ids_raw.split(",") if x.strip()][:40]
            out = {}
            for vid in ids:
                if not re.match(r"^[A-Za-z0-9_-]+$", vid):
                    continue
                fp, _ = find_cached(vid)
                job = JOBS.get(vid)
                dur = job.duration if job else 0
                st = get_progress(vid)
                if fp:
                    touch_file(fp)
                    if not st or st.get("status") != "downloading":
                        set_progress(vid, "done", 100, duration=dur or None)
                        st = get_progress(vid)
                if st:
                    out[vid] = {
                        "status": st.get("status", "idle"),
                        "percent": st.get("percent", 0),
                        "message": st.get("message", ""),
                        "duration": dur or st.get("duration", 0),
                    }
                else:
                    out[vid] = {"status": "idle", "percent": 0, "message": "", "duration": 0}
            self.send_json(200, out)
            return
        m_cache = re.match(r"^/cache-audio/([A-Za-z0-9_-]+)", path)
        if m_cache:
            video_id = m_cache.group(1)
            try:
                fp, mime = ensure_cached(video_id)
                touch_file(fp)
            except Exception as e:
                traceback.print_exc()
                self.send_error(500, str(e))
                return
            self.serve_file(fp, mime)
            return
        m = re.match(r"^/stream/([A-Za-z0-9_-]+)", path)
        if m:
            video_id = m.group(1)
            fp, mime = find_cached(video_id)
            if fp:
                touch_file(fp)
                set_progress(video_id, "done", 100)
                self.serve_file(fp, mime)
                return
            job = get_or_start_job(video_id)
            deadline = time.time() + 45
            while time.time() < deadline:
                fp, mime = find_cached(video_id)
                if fp:
                    touch_file(fp)
                    self.serve_file(fp, mime)
                    return
                with JOBS_LOCK:
                    done = job.done
                    err = job.error
                if done:
                    fp, mime = find_cached(video_id)
                    if fp:
                        touch_file(fp)
                        self.serve_file(fp, mime)
                        return
                    break
                if err:
                    self.send_error(500, err)
                    return
                try:
                    if os.path.exists(job.frag_path) and os.path.getsize(job.frag_path) >= 16384:
                        break
                except OSError:
                    pass
                time.sleep(0.05)
            fp, mime = find_cached(video_id)
            if fp:
                touch_file(fp)
                self.serve_file(fp, mime)
                return
            if job.error and not os.path.exists(job.frag_path):
                self.send_error(500, job.error)
                return
            if not os.path.exists(job.frag_path):
                self.send_error(504, "Таймаут ожидания аудио")
                return
            rng = self.headers.get("Range")
            range_start = 0
            if rng:
                rm = re.match(r"bytes=(\d*)-", rng)
                if rm and rm.group(1):
                    range_start = int(rm.group(1))
            if range_start > 0 and not job.done:
                deadline2 = time.time() + 60
                with job.cond:
                    while not job.done and time.time() < deadline2:
                        job.cond.wait(timeout=0.5)
                fp, mime = find_cached(video_id)
                if fp:
                    touch_file(fp)
                    self.serve_file(fp, mime)
                    return
            print(f"[STREAM] progressive {video_id}", flush=True)
            self.serve_progressive(job)
            return
        self.send_error(404)

    def do_POST(self):
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        length = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(length) if length else b""
        if path == "/search":
            try:
                payload = json.loads(body.decode("utf-8"))
                query = payload.get("query", "").strip()
                limit = int(payload.get("limit", 8))
                source = payload.get("source", "auto")
                print(f"[SEARCH] query={query!r} source={source!r}", flush=True)
                tracks = search_tracks(query, limit, source=source)
                print(f"[SEARCH] найдено: {len(tracks)} (source={tracks[0].get('source') if tracks else '?'})", flush=True)
                self.send_json(200, tracks)
            except Exception as e:
                traceback.print_exc()
                self.send_json(500, {"error": str(e)})
            return
        if path == "/precache":
            try:
                payload = json.loads(body.decode("utf-8")) if body else {}
                ids = payload.get("ids") or []
                if not isinstance(ids, list):
                    ids = []
                precache_ids(ids)
                self.send_json(200, {"ok": True, "queued": len(ids)})
            except Exception as e:
                traceback.print_exc()
                self.send_json(500, {"error": str(e)})
            return
        self.send_error(404)


if __name__ == "__main__":
    detect_local_proxy(force=True)
    _wl = acquire_wakelock()
    cleanup_cache()
    for _ in range(PRECACHE_WORKERS):
        threading.Thread(target=precache_worker, daemon=True).start()
    print(f"Pocket Auto-DJ запущен: http://localhost:{PORT}", flush=True)
    print(f"FFmpeg: {'да' if HAS_FFMPEG else 'нет'}, proxy: {PROXY_URL}, кэш: {CACHE_DIR}", flush=True)
    Server(("0.0.0.0", PORT), Handler).serve_forever()
