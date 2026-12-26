"""Run headless Chromium against synthetic traces on loopback and collect proofs."""
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
from hashlib import sha256
from subprocess import Popen
from time import monotonic
import json
import sys

cache, dest = Path("cache"), Path("browser-cache")
dest.mkdir(exist_ok=False)
inputs = {p.stem:p for p in sorted(cache.glob("*.input"))}
assert len(inputs) == 8
assets = {"/"+name:path for name,path in inputs.items()}
for name in ["v2_browser_wallet.js", "v2_browser_wallet_bg.wasm"]:
    assets["/"+name] = Path("pkg")/name
page = """<script type=module>
try {
  const m = await import('/v2_browser_wallet.js')
  await m.default()
  for (const name of NAMES) {
    const buf = new Uint8Array(await (await fetch('/'+name)).arrayBuffer())
    const start = performance.now()
    const result = m.bench_split(buf)
    const ms = performance.now() - start
    await fetch('/'+name, {method:'POST', body:result, headers:{'time':String(ms)}})
  }
} catch(e) { await fetch('/error',{method:'POST', body:String(e)}) }
</script>""".replace("NAMES",json.dumps(list(inputs))).encode()
rows = []


class Handler(BaseHTTPRequestHandler):
    def log_message(self,*args):
        pass

    def do_GET(self):
        if self.path == "/":
            data, mime = page, "text/html"
        elif self.path in assets:
            data = assets[self.path].read_bytes()
            mime = {".js":"text/javascript",".wasm":"application/wasm"}.get(
                assets[self.path].suffix, "application/octet-stream")
        else:
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Type", mime)
        self.end_headers()
        self.wfile.write(data)

    def do_POST(self):
        name = self.path[1:]
        data = self.rfile.read(int(self.headers["Content-Length"]))
        if name == "error":
            raise RuntimeError(data[:250])
        assert name in inputs and len(data) == 65373
        proof = data[:-1]
        (target,) = cache.glob("genesis-"+name+"-*.bin")
        with (dest/target.name).open("xb") as f:
            f.write(proof)
        row = dict(case=name, ms=round(float(self.headers["time"]),2), attempt=data[-1],
                   bytes=len(proof), sha256=sha256(proof).hexdigest())
        print(json.dumps(row),flush=True)
        rows.append(row)
        self.send_response(204)
        self.end_headers()


class Server(HTTPServer):
    def handle_error(self, *args):
        raise


with Server(("127.0.0.1",0), Handler) as server:
    server.timeout = 2
    proc = Popen([sys.argv[1],"--no-sandbox","--disable-gpu","--disable-background-networking",
                  "--disable-dev-shm-usage","--no-first-run","--user-data-dir="+str(dest.resolve()/"profile"),
                  "http://127.0.0.1:%d/" % server.server_port])
    try:
        deadline = monotonic()+300
        while len(rows)<8:
            assert monotonic()<deadline and proc.poll() is None
            server.handle_request()
    finally:
        if proc.poll() is None:
            proc.terminate()
        proc.wait(timeout=10)
