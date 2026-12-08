#!/usr/bin/env python3
"""Call Of Duel lobby + account server (no dependencies). Run: python3 lobby_server.py [port]

Accounts: players register / log in here and get a token. Every lobby action needs that
token, so nobody can list, create or quick-match lobbies without an account.
Matches in listed lobbies are RELAYED through this server over a WebSocket (/relay), so players
need no port forwarding, VPN or extra app and it works on mobile data. LAN / Join by IP matches
still run directly between the devices.

Accounts are stored in accounts.json next to this file (salted PBKDF2 hashes, never plain text).
NOTE: this speaks plain HTTP. For play over the internet put it behind HTTPS (Caddy / nginx /
Cloudflare Tunnel) so passwords are not sent in the clear."""
import base64, hashlib, hmac, json, os, re, secrets, struct, sys, threading, time, uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(os.environ.get("DATA_DIR", HERE), "accounts.json")
LOCK = threading.Lock()

LOBBIES = {}    # id -> {id, name, host, owner, ip, lan_ips, public_ip, port, players, max, seen, ...}
TTL = 30        # seconds without heartbeat before a lobby disappears
NET_VERSION = 2  # must match NET_VERSION in arena.gd; old clients are refused
NAME_RE = re.compile(r"^[A-Za-z0-9_]{3,16}$")
FAILS = {}      # ip -> [count, first_time]  (login brute-force limiter)

try:
    with open(DB_PATH) as f:
        DB = json.load(f)
except (OSError, ValueError):
    DB = {"users": {}, "tokens": {}}
DB.setdefault("users", {})
DB.setdefault("tokens", {})


def save_db():
    tmp = DB_PATH + ".tmp"
    with open(tmp, "w") as f:
        json.dump(DB, f)
    os.replace(tmp, DB_PATH)


def hash_pw(password, salt):
    return hashlib.pbkdf2_hmac("sha256", password.encode(), bytes.fromhex(salt), 120000).hex()


def prune():
    now = time.time()
    for k in [k for k, v in LOBBIES.items() if now - v["seen"] > TTL]:
        del LOBBIES[k]


def is_private(ip):
    return ip.startswith(("127.", "10.", "192.168.", "169.254.")) or ip == "::1" or \
        re.match(r"^172\.(1[6-9]|2\d|3[01])\.", ip) is not None


# ---------- relay: a dumb pipe between the two players of a lobby (WebSocket, stdlib only) ----------
ROOMS = {}   # lobby id -> {"host": Conn, "guest": Conn or None}
RLOCK = threading.Lock()
WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"


class Conn:
    def __init__(self, sock, rfile):
        self.sock = sock
        self.rfile = rfile
        self.wlock = threading.Lock()
        self.alive = True

    def send(self, opcode, payload):
        n = len(payload)
        head = bytes([0x80 | opcode])
        if n < 126:
            head += bytes([n])
        elif n < 65536:
            head += bytes([126]) + struct.pack(">H", n)
        else:
            head += bytes([127]) + struct.pack(">Q", n)
        try:
            with self.wlock:
                self.sock.sendall(head + payload)
        except OSError:
            self.alive = False

    def text(self, obj):
        self.send(1, json.dumps(obj).encode())

    def close(self):
        self.alive = False
        try:
            self.send(8, b"")
            self.sock.close()
        except OSError:
            pass

    def read_exact(self, n):
        b = self.rfile.read(n)
        if b is None or len(b) < n:
            raise EOFError
        return b

    def recv(self):
        """Next full message -> (opcode, bytes). Answers pings, raises EOFError on close."""
        data, op0 = b"", 0
        while True:
            b1, b2 = self.read_exact(2)
            fin, op = b1 & 0x80, b1 & 0x0F
            n = b2 & 0x7F
            if n == 126:
                n = struct.unpack(">H", self.read_exact(2))[0]
            elif n == 127:
                n = struct.unpack(">Q", self.read_exact(8))[0]
            if n > 1 << 22:
                raise EOFError
            mask = self.read_exact(4) if b2 & 0x80 else None
            p = self.read_exact(n) if n else b""
            if mask:
                p = bytes(c ^ mask[i & 3] for i, c in enumerate(p)) if n < 64 else \
                    (int.from_bytes(p, "big") ^ int.from_bytes((mask * (n // 4 + 1))[:n], "big")).to_bytes(n, "big")
            if op == 8:
                raise EOFError
            if op == 9:
                self.send(10, p)
                continue
            if op == 10:
                continue
            if op in (1, 2):
                op0, data = op, p
            else:  # continuation frame
                data += p
            if fin:
                return op0, data


def relay_session(h):
    """Called from a handler thread once the HTTP request is a WebSocket upgrade for /relay."""
    key = h.headers.get("Sec-WebSocket-Key", "")
    acc = base64.b64encode(hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
    h.wfile.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                   "Sec-WebSocket-Accept: %s\r\n\r\n" % acc).encode())
    h.wfile.flush()
    h.close_connection = True
    c = Conn(h.connection, h.rfile)
    room, role, lid = None, None, None
    try:
        h.connection.settimeout(60)
        op, data = c.recv()
        hello = json.loads(data.decode())
        tok = DB["tokens"].get(str(hello.get("token", "")))
        lid = str(hello.get("room", ""))
        role = hello.get("op")
        if not tok:
            c.text({"op": "error", "msg": "Please log in first"})
            return
        with RLOCK:
            l = LOBBIES.get(lid)
            if l is None:
                c.text({"op": "error", "msg": "That lobby no longer exists"})
                return
            if role == "host":
                if l["owner"] != tok["user"]:
                    c.text({"op": "error", "msg": "Not your lobby"})
                    return
                room = ROOMS[lid] = {"host": c, "guest": None}
                c.text({"op": "ok"})
            elif role == "join":
                room = ROOMS.get(lid)
                if room is None or not room["host"].alive:
                    c.text({"op": "error", "msg": "The host isn't connected yet - try again"})
                    return
                if room["guest"] is not None and room["guest"].alive:
                    c.text({"op": "error", "msg": "Lobby is full"})
                    return
                if l["owner"] == tok["user"]:
                    c.text({"op": "error", "msg": "That's your own lobby"})
                    return
                room["guest"] = c
                l["players"] = 2
                c.text({"op": "ok"})
                room["host"].text({"op": "peer", "state": "joined", "name": tok["user"]})
            else:
                return
        mine, other = ("host", "guest") if role == "host" else ("guest", "host")
        h.connection.settimeout(90)  # game traffic flows constantly; silence means the player is gone
        while True:
            op, data = c.recv()
            if role == "host":
                l["seen"] = time.time()  # an active match keeps its lobby alive
            o = room[other]
            if op == 2 and o is not None and o.alive:
                o.send(2, data)
    except (EOFError, OSError, ValueError, KeyError):
        pass
    finally:
        c.alive = False
        with RLOCK:
            if room is not None and lid:
                if role == "host":
                    g = room["guest"]
                    ROOMS.pop(lid, None)
                    LOBBIES.pop(lid, None)
                    if g is not None:
                        g.text({"op": "peer", "state": "left"})
                        g.close()
                elif room["guest"] is c:
                    room["guest"] = None
                    if lid in LOBBIES:
                        LOBBIES[lid]["players"] = 1  # open for the next challenger
                    if room["host"].alive:
                        room["host"].text({"op": "peer", "state": "left"})
        c.close()


class H(BaseHTTPRequestHandler):
    def _send(self, code, obj):
        b = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b)))
        self.end_headers()
        self.wfile.write(b)

    def _body(self):
        n = min(int(self.headers.get("Content-Length", 0) or 0), 65536)
        try:
            d = json.loads(self.rfile.read(n) or b"{}")
            return d if isinstance(d, dict) else {}
        except ValueError:
            return {}

    def _ip(self):
        return self.headers.get("X-Forwarded-For", self.client_address[0]).split(",")[0].strip()

    def _user(self):
        """Username for the Bearer token on this request, or None."""
        auth = self.headers.get("Authorization", "")
        tok = auth[7:] if auth.startswith("Bearer ") else ""
        t = DB["tokens"].get(tok)
        return t["user"] if t else None

    def _public(self, l, viewer_ip):
        ip = l["ip"]
        # same network as the host (same public IP): use the host's LAN address, internet hairpin rarely works
        if l.get("lan_ips") and l["public_ip"] == viewer_ip:
            ip = l["lan_ips"][0]
        out = {k: l[k] for k in ("id", "name", "host", "port", "pfp", "players", "max", "pc", "relay")}
        out["ip"] = ip
        return out

    def do_GET(self):
        if self.path.startswith("/relay") and self.headers.get("Upgrade", "").lower() == "websocket":
            return relay_session(self)
        with LOCK:
            prune()
            user = self._user()
            if self.path.startswith("/health"):
                return self._send(200, {"ok": True, "version": NET_VERSION})
            if user is None:
                return self._send(401, {"error": "Please log in first"})
            vip = self._ip()
            if self.path.startswith("/me"):
                return self._send(200, {"user": user})
            if self.path.startswith("/lobbies"):
                open_ = [self._public(v, vip) for v in LOBBIES.values()
                         if v["players"] < v["max"] and v["owner"] != user and v["id"] in ROOMS]  # host's relay is up
                return self._send(200, {"lobbies": open_})
        self._send(404, {"error": "not found"})

    def do_POST(self):
        d = self._body()
        ip = self._ip()
        with LOCK:
            prune()
            if self.path in ("/register", "/login"):
                return self._auth(d, ip)
            user = self._user()
            if user is None:
                return self._send(401, {"error": "Please log in first"})
            if self.path == "/logout":
                tok = self.headers.get("Authorization", "")[7:]
                DB["tokens"].pop(tok, None)
                save_db()
                return self._send(200, {"ok": True})
            if self.path == "/create":
                if int(d.get("version", 0)) != NET_VERSION:
                    return self._send(400, {"error": "Update the game: version mismatch"})
                for k in [k for k, v in LOBBIES.items() if v["owner"] == user]:
                    del LOBBIES[k]  # one lobby per account
                lan_ips = [str(x) for x in d.get("lan_ips", []) if isinstance(x, str)][:6]
                host_ip = ip
                if is_private(ip):  # server on the same machine/LAN: hand out the address the host used to reach us
                    host_ip = (self.headers.get("Host", "").split(":")[0] or (lan_ips[0] if lan_ips else ip))
                lid = uuid.uuid4().hex[:8]
                LOBBIES[lid] = {"id": lid, "name": str(d.get("name", "Lobby"))[:24], "host": user, "owner": user,
                                "ip": host_ip, "public_ip": ip, "lan_ips": lan_ips,
                                "port": int(d.get("port", 9999)), "pfp": int(d.get("pfp", 0)) % 8,
                                "players": 1, "max": 2, "pc": bool(d.get("pc", False)), "relay": True, "seen": time.time()}
                return self._send(200, self._public(LOBBIES[lid], ip))
            if self.path == "/heartbeat":
                l = LOBBIES.get(d.get("id"))
                if l and l["owner"] == user:
                    l["seen"] = time.time()
                    return self._send(200, {"ok": True})
                return self._send(404, {"ok": False})
            if self.path == "/close":
                l = LOBBIES.get(d.get("id"))
                if l and l["owner"] == user:
                    del LOBBIES[d["id"]]
                return self._send(200, {"ok": True})
            if self.path == "/quick":  # oldest open lobby (not your own), or tell the client to host one
                open_ = sorted((v for v in LOBBIES.values() if v["players"] < v["max"] and v["owner"] != user and v["id"] in ROOMS),
                               key=lambda v: v["seen"])
                return self._send(200, {"lobby": self._public(open_[0], ip) if open_ else None})
        self._send(404, {"error": "not found"})

    def _auth(self, d, ip):
        now = time.time()
        f = FAILS.get(ip)
        if f and now - f[1] > 300:
            f = None
        if f and f[0] >= 10:
            return self._send(429, {"error": "Too many attempts, wait a few minutes"})
        name = str(d.get("username", "")).strip()
        pw = str(d.get("password", ""))
        if not NAME_RE.match(name):
            return self._send(400, {"error": "Username: 3-16 letters, numbers or _"})
        if len(pw) < 4 or len(pw) > 64:
            return self._send(400, {"error": "Password must be 4-64 characters"})
        key = name.lower()
        users = DB["users"]
        if self.path == "/register":
            if key in users:
                return self._send(409, {"error": "That username is taken"})
            salt = secrets.token_hex(16)
            users[key] = {"name": name, "salt": salt, "hash": hash_pw(pw, salt), "created": int(now)}
        else:
            u = users.get(key)
            if u is None or not hmac.compare_digest(u["hash"], hash_pw(pw, u["salt"])):
                FAILS[ip] = [(f[0] + 1) if f else 1, f[1] if f else now]
                return self._send(401, {"error": "Wrong username or password"})
        FAILS.pop(ip, None)
        tok = secrets.token_hex(24)
        DB["tokens"][tok] = {"user": users[key]["name"], "t": int(now)}
        # keep at most 5 live tokens per account
        mine = sorted((t for t, v in DB["tokens"].items() if v["user"] == users[key]["name"]), key=lambda t: DB["tokens"][t]["t"])
        for t in mine[:-5]:
            del DB["tokens"][t]
        save_db()
        return self._send(200, {"token": tok, "user": users[key]["name"], "version": NET_VERSION})

    def log_message(self, *a):
        pass


if __name__ == "__main__":
    port = int(sys.argv[1]) if len(sys.argv) > 1 else int(os.environ.get("PORT", 8080))
    print(f"Lobby server on :{port}  ({len(DB['users'])} accounts)")
    ThreadingHTTPServer(("0.0.0.0", port), H).serve_forever()
