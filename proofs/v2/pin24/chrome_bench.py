#!/usr/bin/env python3
"""Run headless Chromium against the 8 V2-PIN-8 signed matrix `.input` fixtures
using both 1 thread and 8 threads (SharedArrayBuffer worker pool), collecting
proofs and wall-clock proving times for LiteSVM replay verification.

Usage:
  chrome_bench.py CHROME_BIN INPUT_CACHE_DIR PKG_DIR WEB_DIR OUT_DIR THREADS
"""
from __future__ import annotations

from hashlib import sha256
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
from subprocess import Popen
from time import monotonic
import json
import sys


def main() -> int:
    if len(sys.argv) != 7:
        print(
            "usage: chrome_bench.py CHROME_BIN INPUT_CACHE_DIR PKG_DIR WEB_DIR OUT_DIR THREADS",
            file=sys.stderr,
        )
        return 2
    chrome_bin = sys.argv[1]
    cache = Path(sys.argv[2]).resolve()
    pkg_dir = Path(sys.argv[3]).resolve()
    web_dir = Path(sys.argv[4]).resolve()
    dest = Path(sys.argv[5]).resolve()
    threads = int(sys.argv[6])
    assert threads in (1, 8), f"expected threads 1 or 8, got {threads}"
    dest.mkdir(parents=True, exist_ok=True)

    inputs = {p.stem: p for p in sorted(cache.glob("*.input"))}
    assert len(inputs) == 8, f"expected 8 .input fixtures in {cache}, found {len(inputs)}"

    assets = {"/in/" + name: path for name, path in inputs.items()}
    for name in ("v2_browser_wallet.js", "v2_browser_wallet_bg.wasm"):
        assets["/pkg/" + name] = pkg_dir / name
    assets["/prove-subworker.js"] = web_dir / "prove-subworker.js"

    worker_js = f"""
import init, {{ bench_split_prove, c1_subtrees_range, c2_subtrees_range, folded_subtrees_range }} from '/pkg/v2_browser_wallet.js';

const CTRL_PHASE=0,CTRL_GEN=1,CTRL_NEXT=2,CTRL_TOTAL=3,CTRL_CHUNK=4,CTRL_DONE=5,CTRL_ERR=6,CTRL_JOB_LEN=7;
const SALT_OFFSET=64,OUT_OFFSET=96,TOP_LEAVES_BYTES=8192*32,JOB_OFFSET=OUT_OFFSET+TOP_LEAVES_BYTES,SAB_BYTES=JOB_OFFSET+131072;

async function createPool(mod, threads) {{
  const sab = new SharedArrayBuffer(SAB_BYTES);
  const ctrl = new Int32Array(sab, 0, 16);
  const subworkers = [];
  const numHelpers = threads - 1;
  for (let i = 0; i < numHelpers; i++) {{
    subworkers.push(new Worker('/prove-subworker.js', {{ type: 'module' }}));
  }}
  await Promise.all(subworkers.map(w => new Promise((resolve, reject) => {{
    w.onmessage = e => e.data?.ready ? resolve() : reject(Error(e.data?.error || 'init fail'));
    w.onerror = e => reject(Error(e.message || 'subworker error'));
    w.postMessage({{ op: 'init', module: mod, sab }});
  }})));
  return {{ sab, ctrl, subworkers, numHelpers }};
}}

function runWithPool(pool, fn) {{
  const {{ sab, ctrl, subworkers, numHelpers }} = pool;
  const saltView = new Uint8Array(sab, SALT_OFFSET, 32);
  const outView = new Uint8Array(sab, OUT_OFFSET, TOP_LEAVES_BYTES);
  const jobView = new Uint8Array(sab, JOB_OFFSET, 131072);
  const runPhase = (phase, packed, salt, total, chunk) => {{
    saltView.set(salt);
    jobView.set(packed);
    Atomics.store(ctrl, CTRL_ERR, 0);
    Atomics.store(ctrl, CTRL_DONE, 0);
    Atomics.store(ctrl, CTRL_NEXT, 0);
    Atomics.store(ctrl, CTRL_TOTAL, total);
    Atomics.store(ctrl, CTRL_CHUNK, chunk);
    Atomics.store(ctrl, CTRL_JOB_LEN, packed.length);
    Atomics.store(ctrl, CTRL_PHASE, phase);
    Atomics.add(ctrl, CTRL_GEN, 1);
    Atomics.notify(ctrl, CTRL_GEN, numHelpers);
    try {{
      while (true) {{
        const start = Atomics.add(ctrl, CTRL_NEXT, chunk);
        if (start >= total) break;
        const end = Math.min(start + chunk, total);
        if (phase === 1) outView.set(c1_subtrees_range(packed, salt, start, end), start * 4 * 32);
        else if (phase === 2) outView.set(c2_subtrees_range(packed, salt, start, end), start * 4 * 32);
        else outView.set(folded_subtrees_range(packed, salt, start, end), start * 32);
      }}
    }} catch (err) {{
      Atomics.store(ctrl, CTRL_ERR, 1);
      throw err;
    }} finally {{
      let cur = Atomics.load(ctrl, CTRL_DONE);
      while (cur < numHelpers) {{
        Atomics.wait(ctrl, CTRL_DONE, cur);
        cur = Atomics.load(ctrl, CTRL_DONE);
      }}
    }}
    if (Atomics.load(ctrl, CTRL_ERR) !== 0) throw Error('subworker error');
    return outView.slice();
  }};
  self.aspisSweep = (phase, packed, salt) =>
    runPhase(phase, packed.slice(), salt.slice(), phase === 3 ? 8192 : 2048, [0, 16, 32, 64][phase]);
  try {{
    return fn();
  }} finally {{
    delete self.aspisSweep;
  }}
}}

self.onmessage = async (ev) => {{
  const {{ names, threads }} = ev.data;
  try {{
    const wasmBytes = await (await fetch('/pkg/v2_browser_wallet_bg.wasm')).arrayBuffer();
    const mod = await WebAssembly.compile(wasmBytes);
    await init({{ module_or_path: mod }});
    const parallel = threads > 1;
    const isolated = self.crossOriginIsolated === true && typeof SharedArrayBuffer === 'function';
    if (parallel && !isolated) throw Error('SharedArrayBuffer / crossOriginIsolated unavailable');
    const pool = parallel ? await createPool(mod, threads) : null;
    try {{
      for (const name of names) {{
        const buf = new Uint8Array(await (await fetch('/in/' + name)).arrayBuffer());
        const t0 = performance.now();
        const result = parallel
          ? runWithPool(pool, () => bench_split_prove(buf, true))
          : bench_split_prove(buf, false);
        const ms = performance.now() - t0;
        await fetch('/out/' + name, {{
          method: 'POST',
          body: result,
          headers: {{ 'X-Time': String(ms), 'X-Threads': String(threads), 'X-Isolated': String(isolated) }},
        }});
      }}
    }} finally {{
      if (pool) {{
        for (const w of pool.subworkers) w.terminate();
      }}
    }}
    postMessage({{ done: true }});
  }} catch (e) {{
    await fetch('/error', {{ method: 'POST', body: String(e && e.stack ? e.stack : e) }});
  }}
}};
""".encode()

    page = f"""<!doctype html><script type="module">
const w = new Worker('/bench-worker.js', {{ type: 'module' }});
w.onerror = async (e) => {{ await fetch('/error', {{ method: 'POST', body: 'worker error: ' + e.message }}); }};
w.postMessage({{ names: {json.dumps(list(inputs))}, threads: {threads} }});
</script>""".encode()

    rows = []

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def send_coop(self):
            self.send_header("Cross-Origin-Opener-Policy", "same-origin")
            self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
            self.send_header("Cross-Origin-Resource-Policy", "same-origin")

        def do_GET(self):
            if self.path == "/":
                data, mime = page, "text/html"
            elif self.path == "/bench-worker.js":
                data, mime = worker_js, "text/javascript"
            elif self.path in assets:
                data = assets[self.path].read_bytes()
                mime = {".js": "text/javascript", ".wasm": "application/wasm"}.get(
                    assets[self.path].suffix, "application/octet-stream"
                )
            else:
                return self.send_error(404)
            self.send_response(200)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(len(data)))
            self.send_coop()
            self.end_headers()
            self.wfile.write(data)

        def do_POST(self):
            data = self.rfile.read(int(self.headers["Content-Length"]))
            if self.path == "/error":
                raise RuntimeError(data.decode("utf-8", errors="replace")[:500])
            assert self.path.startswith("/out/")
            name = self.path[len("/out/") :]
            assert name in inputs and len(data) == 65373, (name, len(data))
            proof = data[:-1]
            (target,) = cache.glob("genesis-" + name + "-*.bin")
            (dest / target.name).write_bytes(proof)
            row = dict(
                case=name,
                threads=int(self.headers["X-Threads"]),
                cross_origin_isolated=self.headers["X-Isolated"] == "true",
                ms=round(float(self.headers["X-Time"]), 2),
                attempt=data[-1],
                bytes=len(proof),
                sha256=sha256(proof).hexdigest(),
            )
            print(json.dumps(row), flush=True)
            rows.append(row)
            self.send_response(204)
            self.send_coop()
            self.end_headers()

    class Server(HTTPServer):
        def handle_error(self, *args):
            raise

    prof = dest / f"profile-{threads}t"
    prof.mkdir(parents=True, exist_ok=True)
    with Server(("127.0.0.1", 0), Handler) as server:
        server.timeout = 2
        proc = Popen(
            [
                chrome_bin,
                "--headless=new",
                "--no-sandbox",
                "--disable-gpu",
                "--disable-background-networking",
                "--disable-dev-shm-usage",
                "--no-first-run",
                f"--user-data-dir={prof}",
                f"http://127.0.0.1:{server.server_port}/",
            ]
        )
        try:
            deadline = monotonic() + 300
            while len(rows) < 8:
                assert monotonic() < deadline, "timeout waiting for 8 browser proofs"
                assert proc.poll() is None, f"chrome exited early ({proc.returncode})"
                server.handle_request()
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=10)
            except Exception:
                proc.kill()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
