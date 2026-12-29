#!/usr/bin/env python3
"""Loopback JSON-RPC forwarder with rate-limiting and retry for devnet runs.

Reads the upstream RPC URL from ASPIS_RPC_URL_FILE (preferred) or ASPIS_RPC_URL
environment variable so no endpoint URL or API key appears on command lines or
in logs. Serialises requests with a minimum spacing and retries HTTP 429 and
transient failures with exponential backoff. Keeps no request log beyond counters.

Usage: ASPIS_RPC_URL_FILE=/path/to/rpc-url rpc_throttle8.py <port> [min_spacing_seconds]
"""
import http.server
import json
import os
import pathlib
import sys
import threading
import time
import urllib.error
import urllib.request


def load_upstream() -> str:
    f = os.environ.get("ASPIS_RPC_URL_FILE")
    if f:
        for line in pathlib.Path(f).read_text().splitlines():
            s = line.strip()
            if s and not s.startswith("#"):
                if "=" in s and not s.startswith("http"):
                    s = s.split("=", 1)[1].strip().strip('"').strip("'")
                return s
    u = os.environ.get("ASPIS_RPC_URL", "").strip()
    if u:
        return u
    return "https://api.devnet.solana.com"


UPSTREAM = load_upstream()
PORT = int(sys.argv[1])
SPACING = float(sys.argv[2]) if len(sys.argv) > 2 else 0.06
IS_PUBLIC = "api.devnet.solana.com" in UPSTREAM
SLOW = (
    {"getTransaction": 1.05, "getSignaturesForAddress": 0.6, "getProgramAccounts": 1.05}
    if IS_PUBLIC
    else {"getTransaction": 0.12, "getSignaturesForAddress": 0.12, "getProgramAccounts": 0.25}
)
lock = threading.Lock()
state = {"last": 0.0, "n": 0, "retries": 0, "r429": 0}
last_by: dict[str, float] = {}


def method_of(body: bytes) -> str:
    try:
        return json.loads(body).get("method", "")
    except Exception:
        return ""


def forward(body: bytes) -> tuple[int, bytes]:
    delay = 0.4
    method = method_of(body)
    gap = max(SPACING, SLOW.get(method, 0.0))
    for _ in range(9):
        with lock:
            now = time.monotonic()
            start = max(now, state["last"] + SPACING, last_by.get(method, 0.0) + gap)
            last_by[method] = start
            state["last"] = start
            wait = start - now
        if wait > 0:
            time.sleep(wait)
        try:
            req = urllib.request.Request(UPSTREAM, body, {"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=60) as r:
                return 200, r.read()
        except urllib.error.HTTPError as e:
            if e.code == 429:
                state["r429"] += 1
            if e.code in (429, 502, 503, 504):
                state["retries"] += 1
                ra = e.headers.get("Retry-After")
                time.sleep(float(ra) if ra and ra.replace(".", "").isdigit() else delay)
                delay = min(delay * 2, 8.0)
                continue
            return e.code, e.read()
        except Exception:
            state["retries"] += 1
            time.sleep(delay)
            delay = min(delay * 2, 8.0)
    return 502, b'{"error":"upstream unavailable"}'


class H(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def do_GET(self):
        b = json.dumps(state).encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(b)))
        self.end_headers()
        self.wfile.write(b)

    def do_POST(self):
        n = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(n)
        state["n"] += 1
        code, out = forward(body)
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        self.wfile.write(out)


if __name__ == "__main__":
    http.server.ThreadingHTTPServer(("127.0.0.1", PORT), H).serve_forever()
