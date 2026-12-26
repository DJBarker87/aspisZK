#!/usr/bin/env python3
"""Clone and restore probe for the browser wallet's durable nonce store (PQZOPEN, Z26/Z28/R39).

Drives real headless Chrome with real OPFS through the wallet's own rpc_bridge.js and nonce.js
(served unmodified from the repository root on loopback; no network beyond 127.0.0.1).
Usage: run_nonce_profiles.py <chrome-binary> <repo-root> <work-dir> <out.json>
"""
import json, os, pathlib, shutil, socket, subprocess, sys, threading, time, http.server, functools, urllib.request
import websocket

CHROME, ROOT, WORK, OUT = sys.argv[1], pathlib.Path(sys.argv[2]).resolve(), pathlib.Path(sys.argv[3]).resolve(), pathlib.Path(sys.argv[4]).resolve()
PAGE = "/docs/v2-128/pqzopen/nonce_probe.html"

def free_port():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); p = s.getsockname()[1]; s.close(); return p

class Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *a): pass
    def end_headers(self):
        self.send_header("Cache-Control", "no-store"); super().end_headers()

def serve():
    port = free_port()
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", port), functools.partial(Quiet, directory=str(ROOT)))
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv, port

class Chrome:
    def __init__(self, profile, web_port):
        self.profile, self.web_port = pathlib.Path(profile), web_port
        self.port = free_port()
        self.proc = subprocess.Popen([CHROME, "--headless=new", f"--user-data-dir={self.profile}",
            f"--remote-debugging-port={self.port}", "--no-first-run", "--no-default-browser-check",
            "--disable-background-networking", "--disable-sync", "--disable-component-update", "about:blank"],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(100):
            try:
                urllib.request.urlopen(f"http://127.0.0.1:{self.port}/json/version", timeout=1).read(); break
            except Exception: time.sleep(0.2)
        else: raise RuntimeError("chrome did not start")
    def tab(self):
        req = urllib.request.Request(f"http://127.0.0.1:{self.port}/json/new?http://127.0.0.1:{self.web_port}{PAGE}", method="PUT")
        t = json.load(urllib.request.urlopen(req, timeout=10))
        ws = websocket.create_connection(t["webSocketDebuggerUrl"], timeout=60)
        tab = Tab(ws)
        for _ in range(100):
            if tab.eval("window.ready === true"): return tab
            time.sleep(0.1)
        raise RuntimeError("page not ready")
    def close(self):
        try:
            v = json.load(urllib.request.urlopen(f"http://127.0.0.1:{self.port}/json/version", timeout=2))
            ws = websocket.create_connection(v["webSocketDebuggerUrl"], timeout=5)
            ws.send(json.dumps({"id": 1, "method": "Browser.close"})); ws.close()
        except Exception: pass
        try: self.proc.wait(timeout=15)
        except Exception: self.proc.kill(); self.proc.wait()

class Tab:
    def __init__(self, ws): self.ws, self.n = ws, 0
    def eval(self, expr):
        self.n += 1
        self.ws.send(json.dumps({"id": self.n, "method": "Runtime.evaluate",
            "params": {"expression": expr, "awaitPromise": True, "returnByValue": True}}))
        while True:
            m = json.loads(self.ws.recv())
            if m.get("id") == self.n:
                if "exceptionDetails" in m.get("result", {}): raise RuntimeError(m["result"]["exceptionDetails"])
                return m["result"]["result"].get("value")
    def probe(self, **msg): return self.eval(f"probe({json.dumps(msg)})")

def pair(i): return [f"{i:02x}" * 32, f"{(i * 7 + 1) % 256:02x}" * 32]

def session(profile, web_port, pairs, data=()):
    c = Chrome(profile, web_port)
    try:
        t = c.tab(); r = t.probe(cmd="reserve", pairs=pairs, data=list(data)); t.ws.close(); return r
    finally: c.close()

def main():
    if WORK.exists(): shutil.rmtree(WORK)
    WORK.mkdir(parents=True)
    srv, wp = serve()
    log = {}
    A, SNAP, REST, CLONE, FRESH = (WORK / n for n in ("A", "A_snapshot", "A_restored", "B_clone_of_snapshot", "C_fresh"))
    P = {i: pair(i) for i in range(1, 7)}

    # 1. Profile A reserves P1, P2, a repeat of P1, then data.
    log["A1_reserve_P1_P2_P1again"] = session(A, wp, [P[1], P[2], P[1]], [["k1", "v1"]])
    shutil.copytree(A, SNAP)                                  # Chrome is closed: consistent profile backup
    # 2. A keeps being used after the backup.
    log["A2_reserve_P3_P4_P1"] = session(A, wp, [P[3], P[4], P[1]], [["k2", "v2"]])
    # 3. Backup restored over a profile directory; reopen. P3,P4 were reserved only after the backup.
    shutil.copytree(SNAP, REST)
    log["R_restored_profile_reserve_P3_P4_P1_P2"] = session(REST, wp, [P[3], P[4], P[1], P[2]])
    # 4. Second device restored from the same backup: both devices now use the identical pair P5.
    shutil.copytree(SNAP, CLONE)
    log["A3_current_profile_reserve_P5"] = session(A, wp, [P[5]])
    log["B_clone_reserve_P5"] = session(CLONE, wp, [P[5]])
    # 5. A fresh device (no store) reserving a pair A already used.
    log["C_fresh_reserve_P1"] = session(FRESH, wp, [P[1]])

    # 6. Web Lock scope: two tabs in one profile versus a second profile.
    ca = Chrome(WORK / "L_a", wp); cb = Chrome(WORK / "L_b", wp)
    try:
        t1, t2, t3 = ca.tab(), ca.tab(), cb.tab()
        log["lock"] = {"tab1_profileA_acquires": t1.eval("holdLock()"),
                       "tab2_same_profile_tryLock": t2.eval("tryLock()"),
                       "tab3_other_profile_tryLock": t3.eval("tryLock()")}
        t1.eval("releaseLock()")
    finally:
        ca.close(); cb.close()
    srv.shutdown()
    OUT.write_text(json.dumps(log, indent=1))
    print(json.dumps(log, indent=1))

main()
