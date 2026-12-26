#!/usr/bin/env python3
"""Times Argon2id (wasm, single thread, Web Worker) in headless Chromium. Usage: v2_keys_timing.py <web_dir> <chrome_bin> <out_json> [grid_json]"""
import http.server, json, os, pathlib, socketserver, subprocess, sys, threading, time, urllib.request, tempfile
import websocket
web, chrome, out = pathlib.Path(sys.argv[1]).resolve(), sys.argv[2], pathlib.Path(sys.argv[3])
grid = sys.argv[4] if len(sys.argv) > 4 else "[[65536,1,1],[65536,3,1],[65536,6,1],[65536,9,1],[65536,12,1],[65536,16,1],[32768,6,1],[32768,12,1],[131072,3,1],[131072,6,1]]"
class H(http.server.SimpleHTTPRequestHandler):
    def __init__(s, *a, **k): super().__init__(*a, directory=str(web), **k)
    def log_message(s, *a): pass
srv = socketserver.TCPServer(("127.0.0.1", 0), H); port = srv.server_address[1]
threading.Thread(target=srv.serve_forever, daemon=True).start()
prof = tempfile.mkdtemp(prefix="v2keys-timing-")
cdp = 24700 + os.getpid() % 200
proc = subprocess.Popen([chrome, "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-dev-shm-usage", f"--user-data-dir={prof}", f"--remote-debugging-port={cdp}", "about:blank"], stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
try:
    for _ in range(100):
        try:
            tab = next(t for t in json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp}/json")) if t["type"] == "page"); break
        except Exception: time.sleep(0.2)
    ws = websocket.create_connection(tab["webSocketDebuggerUrl"], timeout=900, suppress_origin=True)
    seq = [0]
    def call(m, p=None):
        seq[0] += 1; ws.send(json.dumps({"id": seq[0], "method": m, "params": p or {}}))
        while True:
            v = json.loads(ws.recv())
            if v.get("id") == seq[0]: return v.get("result")
    call("Runtime.enable"); call("Page.enable")
    q = urllib.parse.quote(grid) if hasattr(urllib, "parse") else grid
    import urllib.parse
    call("Page.navigate", {"url": f"http://127.0.0.1:{port}/keys-timing.html?grid={urllib.parse.quote(grid)}&reps=3"})
    for _ in range(1800):
        r = call("Runtime.evaluate", {"expression": "window.__timing", "returnByValue": True})["result"].get("value")
        if r: break
        time.sleep(0.5)
    assert r and "error" not in r, r
    out.write_text(json.dumps(r, indent=2) + "\n"); print(json.dumps(r["rows"]))
finally:
    proc.terminate(); srv.shutdown()
