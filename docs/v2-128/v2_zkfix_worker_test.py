#!/usr/bin/env python3
"""Node and Headless Chrome tests for the V2 browser worker entropy failure path.

Verifies that when `crypto.getRandomValues` is absent or throws (on chunk 0,
after a partial multi-chunk fill, or from a throwing getter), `speed_chrome_worker.js`
catches the exception inside `hostGetRandom`, wipes the temporary buffer in
`finally`, leaves shared linear memory untouched, returns `-1` to
`env.host_getrandom`, and propagates the documented `Error::Entropy` path
(`rc == -6`, `proof_bytes == 0`, `sha256 == null`, no `error` field, no
exception text).

Usage:
  python3 -B v2_zkfix_worker_test.py --source <reconstructed/source>
  python3 -B v2_zkfix_worker_test.py --source <reconstructed/source> --wasm <prover.wasm>
  python3 -B v2_zkfix_worker_test.py --source <reconstructed/source> --wasm <prover.wasm> --chrome <chrome_bin>
"""
import argparse
import http.server
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading


NODE_MOCK_TEST = r"""
const assert = require("node:assert/strict");
const fs = require("node:fs");
const vm = require("node:vm");

const workerCode = fs.readFileSync(0, "utf8");
const messages = [];
const memory = { buffer: new SharedArrayBuffer(128 * 1024) };
let hostGetRandom = null;
let lastTmp = null;
let fillCalls = 0;

class MockInstance {
  constructor(_module, { env }) {
    hostGetRandom = env.host_getrandom;
    this.exports = {
      self_test: () => 1,
      set_threads: () => {},
      prove_withdrawal: () => (hostGetRandom(16, 32) === 0 ? 65372 : -6),
      prove_transfer: () => (hostGetRandom(16, 32) === 0 ? 65372 : -6),
      shutdown_pool: () => {},
      tree_arity: () => 2,
      tree_levels: () => 21,
      proof_ptr: () => 0,
      proof_len: () => 0,
    };
  }
}

const ctx = {
  self: { postMessage: (m) => messages.push(m) },
  WebAssembly: { Instance: MockInstance },
  crypto: {
    getRandomValues: (view) => {
      lastTmp = view;
      view.fill(++fillCalls);
      return view;
    },
  },
  performance,
};

vm.runInNewContext(workerCode, ctx);

(async () => {
  await ctx.self.onmessage({ data: { role: "coord_init", memory, threads: 1 } });

  // 1. Two successful fills copy into shared memory and wipe the temporary.
  for (let i = 1; i <= 2; i++) {
    assert.equal(hostGetRandom(16, 32), 0);
    assert.ok(new Uint8Array(memory.buffer, 16, 32).every((b) => b === i));
    assert.ok(lastTmp.every((b) => b === 0));
  }

  // 2. Absent crypto API returns -1 and maps to Error::Entropy (-6), no error field.
  new Uint8Array(memory.buffer, 16, 32).fill(0xa5);
  ctx.crypto = undefined;
  assert.equal(hostGetRandom(16, 32), -1);
  assert.ok(new Uint8Array(memory.buffer, 16, 32).every((b) => b === 0xa5));
  await ctx.self.onmessage({ data: { role: "coord_run", kind: "withdrawal" } });
  const absentMsg = messages.at(-1);
  assert.equal(absentMsg.stage, "done");
  assert.equal(absentMsg.rc, -6);
  assert.equal(absentMsg.proof_bytes, 0);
  assert.equal(absentMsg.sha256, null);
  assert.equal("error" in absentMsg, false);

  // 3. Throwing crypto.getRandomValues on chunk 0: returns -1, wipes tmp,
  //    leaves shared memory untouched, posts rc=-6 with no proof and no exception text.
  let seenChunk0 = null;
  ctx.crypto = {
    getRandomValues: (view) => {
      seenChunk0 = view;
      view.fill(0x5c);
      throw new Error("forced entropy exception chunk0");
    },
  };
  for (const kind of ["withdrawal", "transfer"]) {
    new Uint8Array(memory.buffer, 16, 32).fill(0x33);
    await ctx.self.onmessage({ data: { role: "coord_run", kind } });
    const msg = messages.at(-1);
    const raw = JSON.stringify(msg);
    assert.equal(msg.stage, "done");
    assert.equal(msg.rc, -6);
    assert.equal(msg.proof_bytes, 0);
    assert.equal(msg.sha256, null);
    assert.equal("error" in msg, false);
    assert.equal(raw.includes("forced entropy exception"), false);
    assert.ok(seenChunk0 !== null && seenChunk0.every((b) => b === 0));
    assert.ok(new Uint8Array(memory.buffer, 16, 32).every((b) => b === 0x33));
  }

  // 4. Multi-chunk (>65536 B) partial fill where chunk 1 throws:
  //    both chunk 0 and chunk 1 in tmp are wiped in finally, and sharedMem is untouched.
  const chunks = [];
  let callNum = 0;
  ctx.crypto = {
    getRandomValues: (view) => {
      chunks.push(view);
      callNum += 1;
      if (callNum === 1) {
        view.fill(0x77);
        return view;
      }
      view.fill(0x88);
      throw new Error("forced entropy exception chunk1");
    },
  };
  new Uint8Array(memory.buffer, 1024, 70000).fill(0x22);
  assert.equal(hostGetRandom(1024, 70000), -1);
  assert.equal(chunks.length, 2);
  assert.ok(chunks[0].every((b) => b === 0));
  assert.ok(chunks[1].every((b) => b === 0));
  assert.ok(new Uint8Array(memory.buffer, 1024, 70000).every((b) => b === 0x22));

  // 5. Throwing crypto getter is caught inside hostGetRandom without leaking text.
  Object.defineProperty(ctx, "crypto", {
    configurable: true,
    get() {
      throw new Error("forced getter exception");
    },
  });
  await ctx.self.onmessage({ data: { role: "coord_run", kind: "withdrawal" } });
  const getterMsg = messages.at(-1);
  assert.equal(getterMsg.stage, "done");
  assert.equal(getterMsg.rc, -6);
  assert.equal(getterMsg.proof_bytes, 0);
  assert.equal(getterMsg.sha256, null);
  assert.equal("error" in getterMsg, false);
  assert.equal(JSON.stringify(getterMsg).includes("forced getter exception"), false);

  console.log("node_mock_worker: OK (2 fills wiped, absent=-6, throw chunk0/chunk1 wiped=-6, getter=-6, no exception text)");
})().catch((err) => {
  console.error(err);
  process.exitCode = 1;
});
"""


NODE_WASM_TEST = r"""
const assert = require("node:assert/strict");
const fs = require("node:fs");
const vm = require("node:vm");

const workerPath = process.argv[1];
const wasmPath = process.argv[2];
const workerCode = fs.readFileSync(workerPath, "utf8");
const wasmBytes = fs.readFileSync(wasmPath);

(async () => {
  const module = await WebAssembly.compile(wasmBytes);
  const memory = new WebAssembly.Memory({ initial: 640, maximum: 4096, shared: true });
  const messages = [];
  let seenTmp = null;

  const ctx = {
    self: { postMessage: (m) => messages.push(m) },
    WebAssembly,
    crypto: {
      getRandomValues: (view) => {
        seenTmp = view;
        view.fill(0xee);
        throw new Error("forced browser entropy exception");
      },
    },
    performance,
  };

  vm.runInNewContext(workerCode, ctx);

  await ctx.self.onmessage({ data: { role: "coord_init", memory, module, threads: 1 } });
  const initMsg = messages.at(-1);
  assert.equal(initMsg.stage, "allocs");

  for (const kind of ["withdrawal", "transfer"]) {
    seenTmp = null;
    await ctx.self.onmessage({ data: { role: "coord_run", kind } });
    const msg = messages.at(-1);
    const raw = JSON.stringify(msg);
    assert.equal(msg.stage, "done");
    assert.equal(msg.rc, -6, `${kind}: expected Error::Entropy (-6), got ${msg.rc}`);
    assert.equal(msg.proof_bytes, 0);
    assert.equal(msg.sha256, null);
    assert.equal("error" in msg, false);
    assert.equal(raw.includes("forced browser entropy exception"), false);
    assert.ok(seenTmp !== null && seenTmp.length === 32 && seenTmp.every((b) => b === 0));
  }

  ctx.crypto = undefined;
  await ctx.self.onmessage({ data: { role: "coord_run", kind: "withdrawal" } });
  const absentMsg = messages.at(-1);
  assert.equal(absentMsg.stage, "done");
  assert.equal(absentMsg.rc, -6);
  assert.equal(absentMsg.proof_bytes, 0);
  assert.equal(absentMsg.sha256, null);
  assert.equal("error" in absentMsg, false);

  console.log("node_real_wasm_worker: OK (real wasm32 withdrawal/transfer throw & absent -> rc=-6, proof_bytes=0, sha256=null, tmp wiped, no exception text)");
})().catch((err) => {
  console.error(err);
  process.exitCode = 1;
});
"""


def run_node_mock(worker_js: Path) -> None:
    subprocess.run(
        ["node", "-e", NODE_MOCK_TEST],
        input=worker_js.read_bytes(),
        check=True,
    )


def run_node_wasm(worker_js: Path, wasm_path: Path) -> None:
    subprocess.run(
        ["node", "-e", NODE_WASM_TEST, str(worker_js), str(wasm_path)],
        check=True,
    )


def run_chrome_entropy_throw(
    chrome_bin: Path,
    index_html: Path,
    worker_js: Path,
    wasm_path: Path,
) -> dict:
    """Serve the verbatim worker with a test-only crypto.getRandomValues throw override."""
    fault_preamble = (
        "// Test-only fault injection forcing browser entropy failure inside worker.\n"
        "Object.defineProperty(self, 'crypto', {\n"
        "  configurable: true,\n"
        "  value: {\n"
        "    getRandomValues(view) {\n"
        "      view.fill(0xdd);\n"
        "      throw new Error('forced chrome entropy exception');\n"
        "    },\n"
        "  },\n"
        "});\n"
    )
    results = {}
    with tempfile.TemporaryDirectory(prefix="zkfix_chrome_err_") as serve_tmp:
        serve_dir = Path(serve_tmp)
        shutil.copy2(index_html, serve_dir / "index.html")
        shutil.copy2(wasm_path, serve_dir / "prover.wasm")
        (serve_dir / "worker.js").write_text(fault_preamble + worker_js.read_text())

        for kind in ("withdrawal", "transfer"):
            done = threading.Event()
            holder = {}

            class Handler(http.server.SimpleHTTPRequestHandler):
                extensions_map = {
                    **http.server.SimpleHTTPRequestHandler.extensions_map,
                    ".wasm": "application/wasm",
                    ".js": "application/javascript",
                    ".html": "text/html; charset=utf-8",
                }

                def __init__(self, *args, **kwargs):
                    super().__init__(*args, directory=str(serve_dir), **kwargs)

                def end_headers(self):
                    self.send_header("Cross-Origin-Opener-Policy", "same-origin")
                    self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
                    self.send_header("Cross-Origin-Resource-Policy", "same-origin")
                    self.send_header("Cache-Control", "no-store")
                    super().end_headers()

                def do_POST(self):
                    length = int(self.headers.get("Content-Length", "0"))
                    holder["raw"] = self.rfile.read(length).decode("utf-8")
                    self.send_response(200)
                    self.end_headers()
                    self.wfile.write(b"ok")
                    done.set()

                def log_message(self, *args):
                    pass

            srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
            port = srv.server_address[1]
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()

            ud = tempfile.mkdtemp(prefix="zkfix_chrome_ud_")
            url = f"http://127.0.0.1:{port}/index.html?wasm=/prover.wasm&threads=1&kind={kind}"
            cmd = [
                str(chrome_bin),
                "--headless=new",
                "--no-sandbox",
                "--disable-gpu",
                "--no-first-run",
                "--no-default-browser-check",
                f"--user-data-dir={ud}",
                url,
            ]
            if "headless-shell" in chrome_bin.name:
                cmd.remove("--headless=new")

            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            try:
                ok = done.wait(timeout=120)
            finally:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except Exception:
                    proc.kill()
                srv.shutdown()
                shutil.rmtree(ud, ignore_errors=True)

            if not ok:
                raise RuntimeError(f"headless chrome timed out on forced entropy failure ({kind})")

            raw = holder["raw"]
            parsed = json.loads(raw)
            assert parsed.get("cross_origin_isolated") is True, parsed
            assert parsed.get("rc") == -6, parsed
            assert parsed.get("proof_bytes") == 0, parsed
            assert parsed.get("sha256") is None, parsed
            assert "error" not in parsed, parsed
            assert "forced chrome entropy exception" not in raw, raw
            results[kind] = parsed

    print(
        "chrome_real_wasm_entropy_throw: OK "
        f"(withdrawal rc={results['withdrawal']['rc']} proof_bytes={results['withdrawal']['proof_bytes']}, "
        f"transfer rc={results['transfer']['rc']} proof_bytes={results['transfer']['proof_bytes']}, "
        "no error field, no exception text)"
    )
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--wasm", type=Path)
    parser.add_argument("--chrome", type=Path)
    parser.add_argument("--chrome-out", type=Path)
    args = parser.parse_args()

    worker_js = args.source / "speed_chrome_worker.js"
    index_html = args.source / "speed_chrome_index.html"
    run_node_mock(worker_js)
    if args.wasm:
        run_node_wasm(worker_js, args.wasm)
    if args.chrome:
        if not args.wasm:
            parser.error("--chrome requires --wasm")
        res = run_chrome_entropy_throw(args.chrome, index_html, worker_js, args.wasm)
        if args.chrome_out:
            args.chrome_out.write_text(json.dumps(res, indent=2) + "\n")


if __name__ == "__main__":
    main()
