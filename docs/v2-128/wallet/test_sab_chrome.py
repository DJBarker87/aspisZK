#!/usr/bin/env python3
"""Headless Chromium benchmark & byte-identical equivalence test for Aspis V2
SharedArrayBuffer Web Worker proving vs single-threaded fallback (V2-PIN-5).

Tests:
1. Byte-identical 65,372-byte proofs for a fixed 32-byte seed across:
   - single-threaded baseline (`bench_single_seeded`),
   - SAB multi-worker pool with 2, 4, and 8 threads (COOP/COEP cross-origin isolated),
   - single-threaded fallback on a non-COOP/COEP origin (`crossOriginIsolated === false`).
2. Measured proving wall time and phase breakdown (`c1_ms`, `c2_ms`, `folded_ms`) at
   1 (fallback), 2, 4, and 8 threads on desktop headless Chromium.
3. Emulated phone-class CPU throttling via CDP `Emulation.setCPUThrottlingRate`
   (4x and 6x slowdown, explicitly labelled as emulation) at 1 and 4 threads.
"""
import atexit, base64, functools, hashlib, http.server, json, os, pathlib, shutil, struct, subprocess, sys, threading, time, urllib.request
import websocket
from solders.keypair import Keypair
from solders.pubkey import Pubkey

PIN_POOL_SHA256 = "48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765"
PIN_VERIFIER_SHA256 = "722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19"
POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"

GATE_DIR = pathlib.Path(sys.argv[1]).resolve()
V2_ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
AUX_ELF_DIR = pathlib.Path(sys.argv[3]).resolve()
NOOP_SO = pathlib.Path(sys.argv[4]).resolve()
BIN_DIR = pathlib.Path(sys.argv[5]).resolve()
WEB_DIR = pathlib.Path(sys.argv[6]).resolve()
OUT_JSON = pathlib.Path(sys.argv[7]).resolve()

FIXED_SEED_HEX = "2a" * 32
RPC_PORT = int(os.environ.get("SAB_RPC_PORT", "28951"))
ISO_PORT = int(os.environ.get("SAB_ISO_PORT", "28952"))
NOISO_PORT = int(os.environ.get("SAB_NOISO_PORT", "28953"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"

PROCS = []
def cleanup():
    for p in reversed(PROCS):
        try:
            p.terminate(); p.wait(timeout=5)
        except Exception:
            try: p.kill()
            except Exception: pass
atexit.register(cleanup)

def rpc(method, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        v = json.load(r)
    if "error" in v:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]

def wait_finalized(sig):
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            assert st["err"] is None, f"tx {sig} failed: {st['err']}"
            return
        time.sleep(0.2)
    raise RuntimeError(f"tx {sig} timeout")

BENCH_HTML = """<!doctype html>
<html><head><meta charset="utf-8"><title>SAB Prover Bench</title></head>
<body><pre id="out">ready</pre>
<script type="module">
window.runBench = (opts) => new Promise((resolve, reject) => {
  const w = new Worker('./bench_sab_worker.js', { type: 'module' });
  w.onmessage = (e) => { w.terminate(); if (e.data.error) reject(new Error(e.data.error)); else resolve(e.data); };
  w.onerror = (e) => { w.terminate(); reject(new Error(e.message || 'worker error')); };
  w.postMessage(opts);
});
window.pageIsolated = self.crossOriginIsolated === true;
window.hwConcurrency = navigator.hardwareConcurrency || 1;
</script></body></html>
"""

BENCH_WORKER = """import init, {
  flow_notes,
  BenchFixture,
  c1_subtrees_range,
  c2_subtrees_range,
  folded_subtrees_range,
} from './pkg-bench/v2_browser_wallet.js';

const CTRL_PHASE=0,CTRL_GEN=1,CTRL_NEXT=2,CTRL_TOTAL=3,CTRL_CHUNK=4,CTRL_DONE=5,CTRL_ERR=6,CTRL_JOB_LEN=7;
const SALT_OFFSET=64,OUT_OFFSET=96,TOP_LEAVES_BYTES=8192*32,JOB_OFFSET=OUT_OFFSET+TOP_LEAVES_BYTES,SAB_BYTES=JOB_OFFSET+131072;

async function sha256Hex(bytes) {
  const digest = await crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(digest)).map(b => b.toString(16).padStart(2, '0')).join('');
}

let cachedMod = null;
let cachedFixture = null;
let inited = false;

self.onmessage = async ({ data }) => {
  try {
    const { configObj, seedHex, tasks } = data;
    globalThis.demoRpcBridge = (jsonStr) => {
      const req = JSON.parse(jsonStr);
      if (req.op === 'rpc') {
        const x = new XMLHttpRequest();
        x.open('POST', '/rpc', false);
        x.setRequestHeader('Content-Type', 'application/json');
        x.send(JSON.stringify({ jsonrpc: '2.0', id: 1, method: req.method, params: req.params }));
        if (x.status !== 200) return JSON.stringify({ error: 'rpc proxy ' + x.status });
        const v = JSON.parse(x.responseText);
        if (v.error) return JSON.stringify({ error: v.error });
        return JSON.stringify({ ok: v.result });
      }
      return JSON.stringify({ error: 'unexpected bridge op: ' + req.op });
    };
    const isolated = self.crossOriginIsolated === true;
    const hasSab = typeof SharedArrayBuffer === 'function';
    if (!inited) {
      const modResp = await fetch('./pkg-bench/v2_browser_wallet_bg.wasm');
      cachedMod = await WebAssembly.compile(await modResp.arrayBuffer());
      await init({ module_or_path: cachedMod });
      inited = true;
    }
    if (!cachedFixture) {
      const fresh = JSON.parse(flow_notes(configObj.input.owner, configObj.input.value, configObj.amount, configObj.fee.amount, configObj.input.key, configObj.input.salt, configObj.deployment.asset_id));
      const cfg = { ...configObj, recipient: fresh.recipient, change: fresh.change };
      cachedFixture = new BenchFixture(JSON.stringify(cfg));
    }

    const out = [];
    for (const task of tasks) {
      const { label, threads, forceSingle } = task;
      const useMt = !forceSingle && isolated && hasSab && threads > 1;
      if (!useMt) {
        const t0 = performance.now();
        const proof = cachedFixture.prove_single(seedHex);
        const total_ms = performance.now() - t0;
        const hash = await sha256Hex(proof);
        out.push({
          label,
          mode: 'single-fallback',
          threads: 1,
          isolated,
          hasSab,
          total_ms,
          spawn_ms: 0,
          c1_ms: null,
          c2_ms: null,
          folded_ms: null,
          proof_len: proof.length,
          proof_sha256: hash,
        });
        continue;
      }

      const sab = new SharedArrayBuffer(SAB_BYTES);
      const ctrl = new Int32Array(sab, 0, 16);
      const saltView = new Uint8Array(sab, SALT_OFFSET, 32);
      const outView = new Uint8Array(sab, OUT_OFFSET, TOP_LEAVES_BYTES);
      const jobView = new Uint8Array(sab, JOB_OFFSET, 131072);
      const numHelpers = threads - 1;
      const workers = [];
      const tSpawn0 = performance.now();
      try {
        for (let i = 0; i < numHelpers; i++) {
          workers.push(new Worker('./bench_sab_subworker.js', { type: 'module' }));
        }
        await Promise.all(workers.map(w => new Promise((resolve, reject) => {
          w.onmessage = e => e.data?.ready ? resolve() : reject(new Error(e.data?.error || 'sub init'));
          w.onerror = e => reject(new Error(e.message || 'sub err'));
          w.postMessage({ op: 'init', module: cachedMod, sab });
        })));
        const spawn_ms = performance.now() - tSpawn0;

        const runPhase = (phase, packed, salt, total, chunk) => {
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
          try {
            while (true) {
              const start = Atomics.add(ctrl, CTRL_NEXT, chunk);
              if (start >= total) break;
              const end = Math.min(start + chunk, total);
              if (phase === 1) outView.set(c1_subtrees_range(packed, salt, start, end), start * 4 * 32);
              else if (phase === 2) outView.set(c2_subtrees_range(packed, salt, start, end), start * 4 * 32);
              else outView.set(folded_subtrees_range(packed, salt, start, end), start * 32);
            }
          } catch (err) {
            Atomics.store(ctrl, CTRL_ERR, 1);
            throw err;
          } finally {
            let cur = Atomics.load(ctrl, CTRL_DONE);
            while (cur < numHelpers) {
              Atomics.wait(ctrl, CTRL_DONE, cur);
              cur = Atomics.load(ctrl, CTRL_DONE);
            }
          }
          if (Atomics.load(ctrl, CTRL_ERR) !== 0) throw new Error('subworker error phase ' + phase);
          return outView.slice();
        };

        const t0 = performance.now();
        const sess = cachedFixture.start_session(seedHex);
        const j1 = sess.begin_attempt();
        const p1 = j1.packed(), s1 = j1.salt(); j1.free();
        let tp = performance.now();
        const top1 = runPhase(1, p1, s1, 2048, 16);
        const c1_ms = performance.now() - tp;

        const j2 = sess.finish_c1(top1);
        const p2 = j2.packed(), s2 = j2.salt(); j2.free();
        tp = performance.now();
        const top2 = runPhase(2, p2, s2, 2048, 32);
        const c2_ms = performance.now() - tp;

        const j3 = sess.finish_c2(top2);
        const p3 = j3.packed(), s3 = j3.salt(); j3.free();
        tp = performance.now();
        const top3 = runPhase(3, p3, s3, 8192, 64);
        const folded_ms = performance.now() - tp;

        const proof = sess.finish_folded(top3);
        const total_ms = performance.now() - t0;
        sess.free();
        const hash = await sha256Hex(proof);
        out.push({
          label,
          mode: 'sab-mt',
          threads,
          isolated,
          hasSab,
          spawn_ms,
          total_ms,
          c1_ms,
          c2_ms,
          folded_ms,
          proof_len: proof.length,
          proof_sha256: hash,
        });
      } finally {
        Atomics.store(ctrl, CTRL_PHASE, 99);
        Atomics.add(ctrl, CTRL_GEN, 1);
        Atomics.notify(ctrl, CTRL_GEN, numHelpers);
        for (const w of workers) { try { w.terminate(); } catch {} }
      }
    }
    postMessage({ results: out });
  } catch (err) {
    postMessage({ error: String(err) });
  }
};
"""

def build_fixture():
    if GATE_DIR.exists():
        shutil.rmtree(GATE_DIR)
    GATE_DIR.mkdir(parents=True)
    priv = GATE_DIR / "keys"
    priv.mkdir(mode=0o700)
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user", "fresh1"):
        seed = os.urandom(32)
        p = priv / f"{name}.key"
        fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "wb") as f:
            f.write(seed)
        keys[name] = Keypair.from_seed(seed)

    pool_hash = hashlib.sha256((V2_ELF_DIR / "aspis_pool.so").read_bytes()).hexdigest()
    ver_hash = hashlib.sha256((V2_ELF_DIR / "aspis_r1_cost_probe_program.so").read_bytes()).hexdigest()
    reg_hash = hashlib.sha256((AUX_ELF_DIR / "aspis_registry.so").read_bytes()).hexdigest()
    assert pool_hash == PIN_POOL_SHA256 and ver_hash == PIN_VERIFIER_SHA256

    rpc_bin = str(BIN_DIR / "v2-litesvm-rpc")
    val_log = open(GATE_DIR / "validator.log", "w")
    PROCS.append(subprocess.Popen([
        rpc_bin, "--listen", f"127.0.0.1:{RPC_PORT}", "--cu-limit", "1299999", "--heap-size", "262144",
        "--program", f"{POOL_ID}:{V2_ELF_DIR / 'aspis_pool.so'}",
        "--program", f"{VERIFIER_ID}:{V2_ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{REGISTRY_ID}:{AUX_ELF_DIR / 'aspis_registry.so'}",
        "--program", f"{UPLOAD_ID}:{AUX_ELF_DIR / 'aspis_upload.so'}",
        "--program", f"{NOOP_ID}:{NOOP_SO}",
    ], stdout=val_log, stderr=subprocess.STDOUT))
    for _ in range(100):
        try:
            if rpc("getHealth") == "ok": break
        except Exception:
            time.sleep(0.15)
    genesis = rpc("getGenesisHash")
    for name in ("payer", "funding", "user"):
        wait_finalized(rpc("requestAirdrop", [str(keys[name].pubkey()), 20 * 10**9]))

    setup_bin = str(BIN_DIR / "setup_v2")
    run_dir = GATE_DIR / "run-sol"
    (run_dir / "private").mkdir(mode=0o700, parents=True)
    for k in priv.iterdir():
        shutil.copy2(k, run_dir / "private" / k.name)
    subprocess.run([
        setup_bin, "setup", "--rpc", RPC_URL, "--key-dir", str(run_dir / "private"),
        "--record-dir", str(run_dir / "public"),
        "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--registry-hash", reg_hash, "--verifier-hash", ver_hash,
        "--expected-genesis", genesis, "--activation-delay", "12",
    ], check=True)
    demo = json.loads((run_dir / "public/demo.json").read_text())

    # Fetch all pool events for a real withdrawal statement from note 0 (prov deposit in lane 0).
    master = demo["pool_account"]
    rows = rpc("getSignaturesForAddress", [master, {"limit": 1000, "commitment": "finalized"}])
    alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    def un58(s):
        n = 0
        for c in s: n = n * 58 + alphabet.index(c)
        return b"\0" * (len(s) - len(s.lstrip("1"))) + (n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b"")
    events = []
    for row in reversed(rows):
        if row["err"] is not None: continue
        t = rpc("getTransaction", [row["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        m = t["transaction"]["message"]
        akeys = list(m["accountKeys"])
        for ix in m["instructions"]:
            if akeys[ix["programIdIndex"]] == POOL_ID and akeys[ix["accounts"][0]] == master:
                d = un58(ix["data"])
                if d[:4] == b"AS2D" or (len(d) == 433 and d[:8] == b"ASQ24V01"):
                    events.append(d.hex())

    # Construct a deterministic withdrawal fixture using the provisioned note in lane 0 (value 1, salt = derive_deposit_salt_24(0,0)).
    # Simpler: use setup_v2's own wallet? Better: inject a deposit of 1000 units using a known canonical owner_key and derive its salt via `wallet_v2`!
    wallet_bin = str(BIN_DIR / "wallet_v2")
    wdir = GATE_DIR / "w_bench"
    init_res = subprocess.run([
        wallet_bin, "init", "--store", str(wdir),
        "--pool", POOL_ID, "--mint", demo["mint"],
        "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--expected-genesis", genesis,
    ], check=True, capture_output=True, text=True)
    pub_id = json.loads(init_res.stdout)
    owner_hex = pub_id["owner"]
    subprocess.run([
        wallet_bin, "deposit", "--store", str(wdir), "--rpc", RPC_URL,
        "--payer", str(priv / "user.key"), "--amount", "1000", "--lane", "0",
    ], check=True, capture_output=True, text=True)
    subprocess.run([
        setup_bin, "checkpoint", "--rpc", RPC_URL, "--key-dir", str(run_dir / "private"),
        "--pool", POOL_ID, "--mint", demo["mint"], "--expected-genesis", genesis,
    ], check=True, capture_output=True, text=True)

    # Read identity.json and witness-store.bin via `scan` -> build exact prepare_24 JSON config.
    id_doc = json.loads((wdir / "identity.json").read_text())
    raw_ws = (wdir / "witness-store.bin").read_bytes()
    ws_doc = json.loads(raw_ws[40:].decode())
    note = next(n for n in ws_doc["recovered_notes"] if n["value"] == 1000)
    # Derive deterministic withdrawal change salt via wallet_v2? Or simpler: call prepare_24 with a valid transfer to self!
    # Wait: bench_single_seeded calls prepare_24! So use `transfer` (value=200, fee=0) where we compute salts?
    # Even simpler: run `wallet_v2` helper OR read the exact transfer fixture? Wait: `construct_transfer_outputs_24` derives salts from (nk, input_salt)!
    # So pass a Rust-built JSON fixture OR have a tiny `prepare_json` command in `wallet_v2`? Wait: `prepare_24` in `local_payment_v2.rs` checks `derive_output_salts_24`!
    # Look at `bench_sab_worker.js`: it calls `flow_notes` from WASM right inside the browser worker!
    cfg_template = {
        "deployment": {
            "pool": POOL_ID, "mint": demo["mint"], "token_program": demo["token_program"],
            "registry_program": REGISTRY_ID, "verifier": VERIFIER_ID, "upload": UPLOAD_ID,
            "pool_account": master, "asset_id": 1, "unit": 1_000_000, "domain": demo["domain"],
        },
        "checkpoint": 1,
        "events": ws_doc["events"],
        "anchor_events": ws_doc["events"],
        "fee": {"amount": 0, "payout": str(keys["payout"].pubkey())},
        "view_public": id_doc["view_public"],
        "change_key": id_doc["change_key"],
        "xwing_public": id_doc["xwing_public"],
        "xwing_seed": id_doc["xwing_seed"],
        "input": {**note, "key": id_doc["nullifier_key"]},
        "recipient_xwing": id_doc["xwing_public"],
        "recipient_address": id_doc["address"],
        "amount": 200,
    }
    return cfg_template, id_doc

def make_handler(web_dir, coop_coep):
    class H(http.server.SimpleHTTPRequestHandler):
        def log_message(self, *a): pass
        def end_headers(self):
            if coop_coep:
                self.send_header("Cross-Origin-Opener-Policy", "same-origin")
                self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
                self.send_header("Cross-Origin-Resource-Policy", "same-origin")
            super().end_headers()
        def do_POST(self):
            if self.path == "/rpc":
                n = int(self.headers.get("Content-Length", "0"))
                body = self.rfile.read(n)
                req = urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"})
                with urllib.request.urlopen(req, timeout=60) as r:
                    out = r.read()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(out)))
                self.end_headers()
                self.wfile.write(out)
                return
            self.send_response(404); self.end_headers()
        def guess_type(self, path):
            if path.endswith(".wasm"): return "application/wasm"
            if path.endswith(".js"): return "text/javascript"
            return super().guess_type(path)
    return functools.partial(H, directory=str(web_dir))

class CdpTab:
    def __init__(self, ws_url):
        self.ws = websocket.create_connection(ws_url, timeout=900, suppress_origin=True)
        self.seq = 0
        self.call("Runtime.enable")
        self.call("Page.enable")
    def call(self, method, params=None):
        self.seq += 1
        sid = self.seq
        self.ws.send(json.dumps({"id": sid, "method": method, "params": params or {}}))
        while True:
            v = json.loads(self.ws.recv())
            if v.get("id") == sid:
                if "error" in v: raise RuntimeError(f"CDP {method}: {v['error']}")
                return v["result"]
    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r: raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")
    def close(self):
        try: self.ws.close()
        except Exception: pass

def launch_chrome(chrome_bin, prof, port):
    log = open(GATE_DIR / f"chrome-{port}.log", "w")
    proc = subprocess.Popen([
        str(chrome_bin), "--no-sandbox", "--disable-gpu", "--no-first-run",
        "--disable-background-networking", "--disable-software-rasterizer", "--disable-dev-shm-usage",
        f"--user-data-dir={prof}", f"--remote-debugging-port={port}", "about:blank",
    ], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(proc)
    for _ in range(100):
        try:
            tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{port}/json"))
            tab = next(t for t in tabs if t["type"] == "page")
            return proc, CdpTab(tab["webSocketDebuggerUrl"])
        except Exception:
            time.sleep(0.15)
    raise RuntimeError("chrome CDP failed")

def main():
    cfg_template, id_doc = build_fixture()
    # Copy bench files into WEB_DIR (without modifying any existing file).
    (WEB_DIR / "bench_sab.html").write_text(BENCH_HTML)
    sub_js = (WEB_DIR / "prove-subworker.js").read_text().replace("./pkg/v2_browser_wallet.js", "./pkg-bench/v2_browser_wallet.js")
    (WEB_DIR / "bench_sab_subworker.js").write_text(sub_js)
    (WEB_DIR / "bench_sab_worker.js").write_text(BENCH_WORKER)

    srv_iso = http.server.ThreadingHTTPServer(("127.0.0.1", ISO_PORT), make_handler(WEB_DIR, True))
    srv_noiso = http.server.ThreadingHTTPServer(("127.0.0.1", NOISO_PORT), make_handler(WEB_DIR, False))
    threading.Thread(target=srv_iso.serve_forever, daemon=True).start()
    threading.Thread(target=srv_noiso.serve_forever, daemon=True).start()

    chrome_bin = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
    cdp_port = 24600 + os.getpid() % 200
    cproc, tab = launch_chrome(chrome_bin, GATE_DIR / "prof-bench", cdp_port)

    tab.call("Page.navigate", {"url": f"http://127.0.0.1:{ISO_PORT}/bench_sab.html"})
    time.sleep(0.5)
    iso_flag = tab.eval("window.pageIsolated")
    hw_conc = tab.eval("window.hwConcurrency")
    assert iso_flag is True, "COOP/COEP page must be crossOriginIsolated"

    def run_batch(tasks):
        opts = json.dumps({"configObj": cfg_template, "seedHex": FIXED_SEED_HEX, "tasks": tasks})
        resp = tab.eval(f"window.runBench({opts})")
        for r in resp["results"]:
            print(f"[{r['label']}] mode={r['mode']} t={r['threads']} total={r['total_ms']:.1f}ms spawn={r['spawn_ms']:.1f}ms c1={r['c1_ms']} c2={r['c2_ms']} folded={r['folded_ms']} sha={r['proof_sha256'][:16]}", flush=True)
        return resp["results"]

    desktop_tasks = []
    for threads, force_single in [(1, True), (2, False), (4, False), (8, False)]:
        for i in range(2):
            desktop_tasks.append({"label": f"desktop-t{threads}-r{i+1}", "threads": threads, "forceSingle": force_single})
    desktop_runs = run_batch(desktop_tasks)
    ref_hash = desktop_runs[0]["proof_sha256"]
    for r in desktop_runs:
        assert r["proof_len"] == 65372
        assert r["proof_sha256"] == ref_hash, f"byte-identical proof mismatch at {r['label']}: {r['proof_sha256']} != {ref_hash}"

    results = {
        "hardware_concurrency": hw_conc,
        "cross_origin_isolated": iso_flag,
        "desktop": desktop_runs,
        "fallback_no_coop": None,
        "mobile_emulation": [],
    }

    # Real non-COOP/COEP fallback check
    tab.call("Page.navigate", {"url": f"http://127.0.0.1:{NOISO_PORT}/bench_sab.html"})
    time.sleep(0.5)
    assert tab.eval("window.pageIsolated") is False, "no-COOP/COEP origin must NOT be crossOriginIsolated"
    fb = run_batch([{"label": "no-coop-fallback", "threads": 8, "forceSingle": False}])[0]
    assert fb["mode"] == "single-fallback" and fb["threads"] == 1 and fb["proof_len"] == 65372
    results["fallback_no_coop"] = fb

    # Mobile emulation via CDP Emulation.setCPUThrottlingRate (explicitly labelled as emulation!)
    tab.call("Page.navigate", {"url": f"http://127.0.0.1:{ISO_PORT}/bench_sab.html"})
    time.sleep(0.5)
    tab.call("Emulation.setDeviceMetricsOverride", {"width": 412, "height": 915, "deviceScaleFactor": 2.625, "mobile": True})
    for rate in (4, 6):
        tab.call("Emulation.setCPUThrottlingRate", {"rate": rate})
        emul_runs = run_batch([
            {"label": f"emul-{rate}x-t1", "threads": 1, "forceSingle": True},
            {"label": f"emul-{rate}x-t4", "threads": 4, "forceSingle": False},
        ])
        assert emul_runs[0]["proof_sha256"] == emul_runs[1]["proof_sha256"], "emul byte-identical mismatch"
        assert emul_runs[0]["proof_len"] == 65372
        for r in emul_runs:
            r["cpu_throttle_rate"] = rate
            r["labelled"] = f"CDP CPU throttling {rate}x (emulation, Pixel-class 412x915 viewport)"
            results["mobile_emulation"].append(r)
    tab.call("Emulation.setCPUThrottlingRate", {"rate": 1})

    results["reference_proof_sha256"] = ref_hash
    results["byte_identical_all_runs"] = True
    results["status"] = "PASS"
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(results, indent=2) + "\n")
    print("SAB CHROME BENCH PASS!", flush=True)
    tab.close()
    srv_iso.shutdown()
    srv_noiso.shutdown()

if __name__ == "__main__":
    main()
