#!/usr/bin/env python3
"""Cross-origin isolated headless Chrome/Chromium runner for Aspis V2 multithreaded wasm32.

Serves index.html, worker.js, and the .wasm binary with COOP/COEP headers so
`self.crossOriginIsolated === true` and `SharedArrayBuffer` is enabled.

Usage: python3 speed_chrome_run.py <chrome_bin> <serve_dir> <wasm_filename> <threads> <kind> <out_json>
"""
import http.server
import os
import shutil
import subprocess
import sys
import tempfile
import threading

chrome = sys.argv[1]
serve_dir = sys.argv[2]
wasm_name = sys.argv[3]
threads = int(sys.argv[4])
kind = sys.argv[5]
out_path = sys.argv[6]

done = threading.Event()
result = {}


class CoopCoepHandler(http.server.SimpleHTTPRequestHandler):
    extensions_map = {
        **http.server.SimpleHTTPRequestHandler.extensions_map,
        ".wasm": "application/wasm",
        ".js": "application/javascript",
        ".html": "text/html; charset=utf-8",
    }

    def end_headers(self):
        self.send_header("Cross-Origin-Opener-Policy", "same-origin")
        self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def do_POST(self):
        length = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(length).decode("utf-8")
        result["body"] = body
        with open(out_path, "w") as f:
            f.write(body + "\n")
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"ok")
        done.set()

    def log_message(self, *args):
        pass


os.chdir(serve_dir)
srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), CoopCoepHandler)
port = srv.server_address[1]
t = threading.Thread(target=srv.serve_forever, daemon=True)
t.start()

ud = tempfile.mkdtemp(prefix="speed_chrome_")
url = f"http://127.0.0.1:{port}/index.html?wasm=/{wasm_name}&threads={threads}&kind={kind}"
args = [
    chrome,
    "--headless=new",
    "--no-sandbox",
    "--disable-gpu",
    "--no-first-run",
    "--no-default-browser-check",
    f"--user-data-dir={ud}",
    url,
]
# On Linux headless_shell binary doesn't need --headless=new if it's already headless_shell
if "headless-shell" in os.path.basename(chrome):
    args.remove("--headless=new")

proc = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
try:
    ok = done.wait(timeout=300)
finally:
    proc.terminate()
    try:
        proc.wait(timeout=5)
    except Exception:
        proc.kill()
    srv.shutdown()
    shutil.rmtree(ud, ignore_errors=True)

if not ok:
    sys.exit(f"headless chrome timed out for {wasm_name} threads={threads} kind={kind}")
print(result["body"])
