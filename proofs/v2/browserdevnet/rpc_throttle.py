#!/usr/bin/env python3
"""Loopback JSON-RPC forwarder to the public Solana devnet endpoint.

Serialises requests with a minimum spacing (longer for getTransaction, which the public endpoint
limits to ten calls per window per address) and retries HTTP 429 and transient failures with
exponential backoff, so the pinned services (which do not retry) can run against the public
endpoint. It forwards only to https://api.devnet.solana.com and keeps no request log beyond
counters.

Usage: rpc_throttle.py <port> [min_spacing_seconds]
"""
import http.server, json, sys, threading, time, urllib.error, urllib.request

UPSTREAM = "https://api.devnet.solana.com"
PORT = int(sys.argv[1])
SPACING = float(sys.argv[2]) if len(sys.argv) > 2 else 0.12
SLOW = {"getTransaction": 1.05, "getSignaturesForAddress": 0.6, "getProgramAccounts": 1.05}
lock = threading.Lock()
state = {"last": 0.0, "n": 0, "retries": 0, "r429": 0}

last_by = {}
def method_of(body):
    try:
        return json.loads(body).get("method", "")
    except Exception:
        return ""

def forward(body):
    delay = 0.5
    method = method_of(body)
    gap = max(SPACING, SLOW.get(method, 0.0))
    for attempt in range(9):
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
    def log_message(self, *a): pass
    def do_GET(self):
        b = json.dumps(state).encode()
        self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    def do_POST(self):
        n = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(n)
        state["n"] += 1
        code, out = forward(body)
        self.send_response(code)
        self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(out)))
        self.end_headers(); self.wfile.write(out)

http.server.ThreadingHTTPServer(("127.0.0.1", PORT), H).serve_forever()
