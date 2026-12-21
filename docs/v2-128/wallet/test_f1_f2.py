#!/usr/bin/env python3
"""Live LiteSVM + headless Chromium regression suite for REFEREE-WALLET3 defects F1 and F2.

Verifies against the frozen V2-PIN-3 Pool ELF (f1eb3289...) and Verifier ELF (682fb573...):
  F1a: Lost AS2D v2 browser deposit race BEFORE simulateTransaction clears pending markers
       and succeeds on immediate retry (re-reading the lane's live next_leaf_index).
  F1b: Lost AS2D v2 browser deposit race AFTER simulateTransaction passes and BEFORE
       sendTransaction is accepted clears deposit-submitted, deposit-pending, and notes
       durably in OPFS; immediate retry re-reads next_leaf_index and succeeds cleanly
       with zero lost funds and zero duplicate deposits.
  F1c: Ambiguous HTTP 502 transport failure on sendTransaction retains deposit-submitted and
       deposit-pending (with blockhash and lastValidBlockHeight) in OPFS. Retry while
       getBlockHeight <= lastValidBlockHeight is refused ("previous shield not yet confirmed");
       once getBlockHeight > lastValidBlockHeight with getSignatureStatuses == [null], retry
       clears the expired marker durably, re-reads next_leaf_index, and settles cleanly.
  F2:  Two distinct funded SPL depositors racing across threading.Barrier(2) against
       cosigner_v2 for the same (lane_id, expected_leaf_index) receive [200, 409]; only
       one deposit lands on chain, and zero sponsor lamports are wasted on a loser.
       A subsequent cosign request for the same (lane_id, expected_leaf_index) after
       finalization sees the updated live lane sequence cleanly.

Usage:
  python3 test_f1_f2.py <gate_dir> <pin_elf_dir> <aux_elf_dir> <bins_dir> <web_dir> <server_py> <out_json>
"""
import atexit, base64, hashlib, http.client, http.server, json, os, pathlib, shutil, struct, subprocess, sys, threading, time, urllib.request
import websocket
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import MessageV0
from solders.pubkey import Pubkey
from solders.system_program import CreateAccountParams, create_account
from solders.transaction import VersionedTransaction

PIN_POOL_SHA256 = "f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f"
PIN_VERIFIER_SHA256 = "682fb573675f2e22543a1ed333bafe3a542348f226f1bd1806d8cd2155a66239"

POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
COMPUTE_BUDGET_ID = "ComputeBudget111111111111111111111111111111"
TOKEN_PROGRAM_ID = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"

RPC_PORT = int(os.environ.get("F1F2_RPC_PORT", "29970"))
PROXY_PORT = RPC_PORT + 1
SOL_RELAYER_PORT = RPC_PORT + 2
SOL_DEMO_PORT = RPC_PORT + 3
SPL_COSIGN_PORT = RPC_PORT + 4
CDP_PORT = int(os.environ.get("F1F2_CDP_PORT", "31490"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"

PROCS = []


def cleanup():
    for p in reversed(PROCS):
        try:
            p.terminate()
            p.wait(timeout=4)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass


atexit.register(cleanup)


def write_secret(path: pathlib.Path, data: bytes):
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def rpc_raw(method, params=None, url=RPC_URL):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(url, body, {"Content-Type": "application/json"}), timeout=60) as r:
        return json.load(r)


def rpc(method, params=None, url=RPC_URL):
    v = rpc_raw(method, params, url)
    if "error" in v:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def wait_finalized(sig, allow_err=False):
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            if not allow_err:
                assert st["err"] is None, f"tx {sig} failed: {st['err']}"
            return st
        time.sleep(0.15)
    raise RuntimeError(f"tx {sig} not finalized")


def post_direct(port, path, body, ctype="application/json"):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=60)
    c.request("POST", path, body, {"Content-Type": ctype, "Content-Length": str(len(body))})
    r = c.getresponse()
    b = r.read()
    c.close()
    return r.status, b


def start_service(bin_path, cfg_path, port, log_path, health_path="/fees"):
    log = open(log_path, "w")
    p = subprocess.Popen([str(bin_path), str(cfg_path)], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(p)
    for _ in range(50):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}{health_path}", timeout=2) as r:
                return p, json.load(r)
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"service {bin_path} on {port} failed to start")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def create_spl_account_and_mint(payer_kp, mint_pk, owner_pk, raw_amount):
    acct_kp = Keypair()
    tok_pk = Pubkey.from_string(TOKEN_PROGRAM_ID)
    rent = rpc("getMinimumBalanceForRentExemption", [165])
    ix_ca = create_account(CreateAccountParams(from_pubkey=payer_kp.pubkey(), to_pubkey=acct_kp.pubkey(), lamports=rent, space=165, owner=tok_pk))
    ix_init = Instruction(tok_pk, bytes([18]) + bytes(owner_pk), [AccountMeta(acct_kp.pubkey(), False, True), AccountMeta(mint_pk, False, False)])
    ix_mt = Instruction(tok_pk, bytes([7]) + struct.pack("<Q", raw_amount), [AccountMeta(mint_pk, False, True), AccountMeta(acct_kp.pubkey(), False, True), AccountMeta(payer_kp.pubkey(), True, False)])
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = VersionedTransaction(MessageV0.try_compile(payer_kp.pubkey(), [ix_ca, ix_init, ix_mt], [], bh), [payer_kp, acct_kp])
    wait_finalized(rpc("sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "skipPreflight": False}]))
    return acct_kp


def asne_payload(tag: int) -> bytes:
    p = bytearray([tag & 0xff] * 152)
    p[0:4] = b"ASNE"
    p[4] = 2
    p[5] = 2
    p[6:8] = struct.pack(">H", 0)
    p[8:10] = struct.pack(">H", 1)
    p[10:12] = struct.pack(">H", 3)
    p[12:14] = struct.pack(">H", 112)
    p[14] = 0
    return bytes(p)


def build_as2d_v2_data(owner_10_u32, amount, lane_id, expected_leaf_index, payload=b""):
    hdr = bytearray(64)
    hdr[0:4] = b"AS2D"
    hdr[4] = 2
    hdr[5] = 0
    hdr[6] = 24
    hdr[7] = 0
    for i, w in enumerate(owner_10_u32):
        struct.pack_into("<I", hdr, 8 + 4 * i, w)
    struct.pack_into("<I", hdr, 48, amount)
    hdr[52] = lane_id
    hdr[53] = 0
    struct.pack_into("<H", hdr, 54, len(payload))
    struct.pack_into("<Q", hdr, 56, expected_leaf_index)
    return bytes(hdr) + payload


def get_lane_seq(lane_b58: str) -> int:
    raw = base64.b64decode(rpc("getAccountInfo", [lane_b58, {"encoding": "base64", "commitment": "confirmed"}])["value"]["data"][0])
    return struct.unpack_from("<Q", raw, 80)[0]


def send_direct_sol_as2d(payer_kp, sol_demo, lane_id, expected_seq, amount_units=1, skip_preflight=True):
    pool_pk = Pubkey.from_string(POOL_ID)
    master_pk = Pubkey.from_string(sol_demo["pool_account"])
    vault_pk = Pubkey.from_string(sol_demo["vault"])
    lane_pk = Pubkey.from_string(sol_demo["lanes"][lane_id])
    page_num = expected_seq // 128
    page_pk = Pubkey.find_program_address([b"aspis-pool-root-page-v1", bytes(lane_pk), struct.pack("<Q", page_num)], pool_pk)[0]
    owner = [100 + lane_id, 200, 300, 400, 500, 600, 700, 800, 900, 1000]
    data = build_as2d_v2_data(owner, amount_units, lane_id, expected_seq, asne_payload(0x41))
    cu_ix = Instruction(Pubkey.from_string(COMPUTE_BUDGET_ID), bytes([2]) + struct.pack("<I", 1_299_999), [])
    dep_ix = Instruction(pool_pk, data, [
        AccountMeta(master_pk, False, False), AccountMeta(lane_pk, False, True),
        AccountMeta(page_pk, False, True), AccountMeta(payer_kp.pubkey(), True, True),
        AccountMeta(vault_pk, False, True), AccountMeta(Pubkey.default(), False, False),
    ])
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = VersionedTransaction(MessageV0.try_compile(payer_kp.pubkey(), [cu_ix, dep_ix], [], bh), [payer_kp])
    return rpc_raw("sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "skipPreflight": skip_preflight}])


def extract_target_lane(tx_b64: str, lanes_list):
    raw = base64.b64decode(tx_b64)
    n_sigs = raw[0]
    msg = raw[1 + 64 * n_sigs:]
    # v0 message: [0x80, req, ro_s, ro_u, n_keys, keys...]
    pos = 4
    n_keys = msg[pos]
    pos += 1
    lanes_set = {bytes(Pubkey.from_string(l)): i for i, l in enumerate(lanes_list)}
    for _ in range(n_keys):
        k = msg[pos:pos + 32]
        pos += 32
        if k in lanes_set:
            return lanes_set[k]
    return None


class RaceAndExpiryProxy:
    """Controllable RPC proxy supporting race injection and dropped sendTransaction + blockHeight override."""
    def __init__(self, listen_port, upstream_port, inject_cb):
        self.upstream_port = upstream_port
        self.inject_cb = inject_cb
        self.lock = threading.Lock()
        self.armed_method = None
        self.drop_next_send = False
        self.block_height_override = None
        self.fired_lane = None
        self.dropped_send = False
        proxy = self

        class H(http.server.BaseHTTPRequestHandler):
            def log_message(self, *a): pass
            def do_POST(self):
                n = int(self.headers.get("Content-Length", "0"))
                body = self.rfile.read(n)
                try:
                    req = json.loads(body)
                    method = req.get("method")
                except Exception:
                    req, method = None, None
                should_inject = False
                should_drop = False
                bh_override = None
                tx_b64 = None
                with proxy.lock:
                    if proxy.armed_method and method == proxy.armed_method:
                        proxy.armed_method = None
                        should_inject = True
                        tx_b64 = (req.get("params") or [None])[0]
                    elif proxy.drop_next_send and method == "sendTransaction":
                        proxy.drop_next_send = False
                        proxy.dropped_send = True
                        should_drop = True
                    if method == "getBlockHeight" and proxy.block_height_override is not None:
                        bh_override = proxy.block_height_override
                if should_drop:
                    msg = b'{"error":"simulated RPC drop"}'
                    self.send_response(502)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(msg)))
                    self.end_headers()
                    self.wfile.write(msg)
                    return
                if bh_override is not None:
                    resp = json.dumps({"jsonrpc": "2.0", "id": req.get("id", 1), "result": bh_override}).encode()
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(resp)))
                    self.end_headers()
                    self.wfile.write(resp)
                    return
                if should_inject and tx_b64:
                    proxy.fired_lane = proxy.inject_cb(tx_b64)
                c = http.client.HTTPConnection("127.0.0.1", proxy.upstream_port, timeout=60)
                c.request("POST", self.path, body, {"Content-Type": "application/json", "Content-Length": str(len(body))})
                r = c.getresponse()
                resp = r.read()
                c.close()
                self.send_response(r.status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(resp)))
                self.end_headers()
                self.wfile.write(resp)

        self.srv = http.server.ThreadingHTTPServer(("127.0.0.1", listen_port), H)
        threading.Thread(target=self.srv.serve_forever, daemon=True).start()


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
                if "error" in v:
                    raise RuntimeError(f"CDP {method}: {v['error']}")
                return v["result"]
    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")
    def wait_for(self, expr, timeout=180, label="cond"):
        end = time.time() + timeout
        while time.time() < end:
            val = self.eval(expr)
            if val:
                return val
            time.sleep(0.25)
        raise TimeoutError(f"timeout waiting for {label}")
    def close(self):
        try: self.ws.close()
        except Exception: pass


def launch_chrome(chrome_bin, prof_dir, cdp_port, log_path):
    if prof_dir.exists():
        shutil.rmtree(prof_dir)
    prof_dir.mkdir(parents=True)
    lf = open(log_path, "w")
    p = subprocess.Popen([
        str(chrome_bin), "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-background-networking",
        f"--user-data-dir={prof_dir}", f"--remote-debugging-port={cdp_port}", "about:blank",
    ], stdout=lf, stderr=subprocess.STDOUT)
    PROCS.append(p)
    for _ in range(60):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json/list", timeout=2) as r:
                pages = [x for x in json.load(r) if x.get("type") == "page"]
                if pages:
                    return p, CdpTab(pages[0]["webSocketDebuggerUrl"])
        except Exception:
            time.sleep(0.25)
    raise RuntimeError("chrome failed")


def connect_page(tab, demo_port, test_key, run_tag="f1f2"):
    tab.call("Page.navigate", {"url": f"http://127.0.0.1:{demo_port}/demo/?provider=test&key={test_key}&run={run_tag}"})
    tab.wait_for("Boolean(document.querySelector('#connect') && window.__dbg)", 30, "connect btn")
    time.sleep(0.5)
    tab.eval("document.querySelector('#connect').click()")
    tab.wait_for("Boolean(window.demoResult && window.syncResult)", 90, "connect+sync")
    assert not tab.eval("window.demoResult.error"), tab.eval("window.demoResult")
    assert not tab.eval("window.syncResult.error"), tab.eval("window.syncResult")


def ui_shield(tab, amount_str):
    tab.eval(f"""(() => {{
      window.demoResult = null;
      document.querySelector('#open-shield').click();
      const inp = document.querySelector('#deposit-amount');
      inp.value = '{amount_str}'; inp.dispatchEvent(new Event('input'));
      document.querySelector('#deposit').click();
    }})()""")
    res = tab.wait_for("window.demoResult", 120, f"shield {amount_str}")
    if not res.get("error"):
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 60, "home")
    return res


def read_opfs_deposit_state(tab):
    return tab.eval("""
      (async () => {
        const root = await navigator.storage.getDirectory();
        const dir = await root.getDirectoryHandle('aspis-v2-rpc-bridge');
        const txt = await (await (await dir.getFileHandle('ledger.jsonl')).getFile()).text();
        let depSub = null, depPend = null;
        for (const line of txt.split('\\n').filter(Boolean)) {
          const row = JSON.parse(line);
          if (row.entry?.kind === 'data' && String(row.entry.key).endsWith('-deposit-submitted')) depSub = row.entry.value;
          if (row.entry?.kind === 'data' && String(row.entry.key).endsWith('-deposit-pending')) depPend = row.entry.value;
        }
        return { deposit_submitted: depSub, deposit_pending: depPend };
      })()
    """)


def main():
    gate = pathlib.Path(sys.argv[1]).resolve()
    pin_elf = pathlib.Path(sys.argv[2]).resolve()
    aux_elf = pathlib.Path(sys.argv[3]).resolve()
    bins = pathlib.Path(sys.argv[4]).resolve()
    web = pathlib.Path(sys.argv[5]).resolve()
    server_py = pathlib.Path(sys.argv[6]).resolve()
    out_json = pathlib.Path(sys.argv[7]).resolve()

    assert sha256_file(pin_elf / "aspis_pool.so") == PIN_POOL_SHA256, "Pool ELF mismatch"
    assert sha256_file(pin_elf / "aspis_r1_cost_probe_program.so") == PIN_VERIFIER_SHA256, "Verifier ELF mismatch"

    if gate.exists():
        shutil.rmtree(gate)
    gate.mkdir(parents=True)
    priv = gate / "private"
    priv.mkdir(mode=0o700)

    keys = {n: Keypair() for n in ["payer", "governance", "funding", "user", "payout", "racer", "sponsor_spl", "dep1", "dep2"]}
    for n, kp in keys.items():
        write_secret(priv / f"{n}.key", bytes(kp)[:32])

    lproc = subprocess.Popen([
        str(bins / "v2-litesvm-rpc"), "--listen", f"127.0.0.1:{RPC_PORT}",
        "--cu-limit", "1299999", "--heap-size", "262144",
        "--program", f"{POOL_ID}:{pin_elf / 'aspis_pool.so'}",
        "--program", f"{VERIFIER_ID}:{pin_elf / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{REGISTRY_ID}:{aux_elf / 'aspis_registry.so'}",
        "--program", f"{UPLOAD_ID}:{aux_elf / 'aspis_upload.so'}",
        "--program", f"{NOOP_ID}:{aux_elf / 'spl_noop.so'}",
    ], stdout=open(gate / "validator.log", "w"), stderr=subprocess.STDOUT)
    PROCS.append(lproc)
    for _ in range(50):
        try:
            if rpc("getHealth") == "ok":
                break
        except Exception:
            time.sleep(0.2)
    genesis = rpc("getGenesisHash")
    for n, lam in (("payer", 200_000_000_000), ("funding", 50_000_000_000), ("user", 50_000_000_000),
                   ("payout", 5_000_000_000), ("racer", 20_000_000_000),
                   ("sponsor_spl", 10_000_000_000), ("dep1", 10_000_000_000), ("dep2", 10_000_000_000)):
        wait_finalized(rpc("requestAirdrop", [str(keys[n].pubkey()), lam]))

    reg_hash = sha256_file(aux_elf / "aspis_registry.so")
    ver_hash = sha256_file(pin_elf / "aspis_r1_cost_probe_program.so")

    # Setup SOL and SPL pools
    sol_run = gate / "sol"
    (sol_run / "private").mkdir(parents=True, mode=0o700)
    for fn in ("payer.key", "governance.key", "funding.key", "payout.key", "user.key"):
        shutil.copy2(priv / fn, sol_run / "private" / fn)
    test_key = os.urandom(16).hex()
    write_secret(sol_run / "private/test-provider.enabled", test_key.encode())
    subprocess.check_call([
        str(bins / "setup_v2"), "setup", "--rpc", RPC_URL,
        "--key-dir", str(sol_run / "private"), "--record-dir", str(sol_run / "public"),
        "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--registry-hash", reg_hash, "--verifier-hash", ver_hash,
        "--expected-genesis", genesis, "--activation-delay", "12",
    ])
    sol_demo = json.loads((sol_run / "public/demo.json").read_text())

    spl_run = gate / "spl"
    (spl_run / "private").mkdir(parents=True, mode=0o700)
    for fn in ("payer.key", "governance.key", "funding.key", "payout.key", "user.key"):
        shutil.copy2(priv / fn, spl_run / "private" / fn)
    subprocess.check_call([
        str(bins / "setup_v2"), "setup", "--spl", "--rpc", RPC_URL,
        "--key-dir", str(spl_run / "private"), "--record-dir", str(spl_run / "public"),
        "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--registry-hash", reg_hash, "--verifier-hash", ver_hash,
        "--expected-genesis", genesis, "--activation-delay", "12",
    ])
    spl_demo = json.loads((spl_run / "public/demo.json").read_text())

    results = {}

    # === F2: Sponsored SPL cosigner_v2 concurrent race for same (lane=0, expected_leaf_index) ===
    cosign_cfg = gate / "cosigner-spl.json"
    cosign_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{SPL_COSIGN_PORT}", "rpc_url": RPC_URL,
        "deposit_sponsor_key_path": str(priv / "sponsor_spl.key"),
        "cosign_state_path": str(gate / "cosign-state/sponsor.json"),
        "pool": POOL_ID, "mint": spl_demo["mint"], "asset_id": 77, "unit": 1000,
        "limits": {"cosign_per_hour": 50, "cosign_spend_lamports_per_hour": 50_000_000},
    }, indent=2))
    start_service(bins / "cosigner_v2", cosign_cfg, SPL_COSIGN_PORT, gate / "cosigner-spl.log")

    pool_pk = Pubkey.from_string(POOL_ID)
    spl_mint = Pubkey.from_string(spl_demo["mint"])
    spl_master = Pubkey.from_string(spl_demo["pool_account"])
    spl_vault = Pubkey.from_string(spl_demo["vault"])
    spl_lane0 = Pubkey.from_string(spl_demo["lanes"][0])
    spl_page0 = Pubkey.find_program_address([b"aspis-pool-root-page-v1", bytes(spl_lane0), struct.pack("<Q", 0)], pool_pk)[0]
    sp_pk = keys["sponsor_spl"].pubkey()
    dep1_ata = create_spl_account_and_mint(keys["payer"], spl_mint, keys["dep1"].pubkey(), 50_000).pubkey()
    dep2_ata = create_spl_account_and_mint(keys["payer"], spl_mint, keys["dep2"].pubkey(), 50_000).pubkey()
    dummy_owner = [11, 22, 33, 44, 55, 66, 77, 88, 99, 101]

    def build_cosign_msg(user_kp, src_ata, expected_seq, tag):
        data = build_as2d_v2_data(dummy_owner, 5, 0, expected_seq, asne_payload(tag))
        ix_dep = Instruction(pool_pk, data, [
            AccountMeta(spl_master, False, False), AccountMeta(spl_lane0, False, True),
            AccountMeta(spl_page0, False, True), AccountMeta(spl_mint, False, False),
            AccountMeta(src_ata, False, True), AccountMeta(user_kp.pubkey(), True, False),
            AccountMeta(spl_vault, False, True), AccountMeta(Pubkey.from_string(TOKEN_PROGRAM_ID), False, False),
        ])
        ix_lim = Instruction(Pubkey.from_string(COMPUTE_BUDGET_ID), bytes([2]) + struct.pack("<I", 1_000_000), [])
        ix_prc = Instruction(Pubkey.from_string(COMPUTE_BUDGET_ID), bytes([3]) + struct.pack("<Q", 100_000), [])
        bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
        return bytes([0x80]) + bytes(MessageV0.try_compile(sp_pk, [ix_lim, ix_prc, ix_dep], [], bh))

    seq0_before = get_lane_seq(spl_demo["lanes"][0])
    rm1 = build_cosign_msg(keys["dep1"], dep1_ata, seq0_before, 11)
    rm2 = build_cosign_msg(keys["dep2"], dep2_ata, seq0_before, 22)
    u1 = bytes(keys["dep1"].sign_message(rm1))
    u2 = bytes(keys["dep2"].sign_message(rm2))
    race_res = [None, None]
    bar = threading.Barrier(2)

    def hit(idx, rm, usig):
        bar.wait()
        sc, sb = post_direct(SPL_COSIGN_PORT, "/cosign-deposit", json.dumps({"message": rm.hex(), "user_signature": usig.hex()}).encode())
        race_res[idx] = (sc, json.loads(sb))

    t1 = threading.Thread(target=hit, args=(0, rm1, u1))
    t2 = threading.Thread(target=hit, args=(1, rm2, u2))
    t1.start(); t2.start(); t1.join(); t2.join()

    statuses = sorted(r[0] for r in race_res)
    assert statuses == [200, 409], f"F2 regression: expected [200, 409], got {race_res}"

    sp_before = rpc("getBalance", [str(sp_pk), {"commitment": "finalized"}])["value"]
    vault_before = int(rpc("getTokenAccountBalance", [spl_demo["vault"], {"commitment": "finalized"}])["value"]["amount"])
    for (sc, body), rm, usig in zip(race_res, (rm1, rm2), (u1, u2)):
        if sc == 200:
            wire = bytes([2]) + bytes.fromhex(body["signature"]) + usig + rm
            sig = rpc("sendTransaction", [base64.b64encode(wire).decode(), {"encoding": "base64", "skipPreflight": True}])
            wait_finalized(sig)
    sp_after = rpc("getBalance", [str(sp_pk), {"commitment": "finalized"}])["value"]
    vault_after = int(rpc("getTokenAccountBalance", [spl_demo["vault"], {"commitment": "finalized"}])["value"]["amount"])
    seq0_after = get_lane_seq(spl_demo["lanes"][0])
    assert seq0_after - seq0_before == 1
    assert vault_after - vault_before == 5_000
    assert sp_before - sp_after == 110_000

    # After winner finalizes, next leaf index is accepted cleanly.
    rm_next = build_cosign_msg(keys["dep2"], dep2_ata, seq0_after, 33)
    u_next = bytes(keys["dep2"].sign_message(rm_next))
    sc_next, sb_next = post_direct(SPL_COSIGN_PORT, "/cosign-deposit", json.dumps({"message": rm_next.hex(), "user_signature": u_next.hex()}).encode())
    assert sc_next == 200, f"expected next leaf cosign 200, got {sc_next} {sb_next}"

    results["F2_cosigner_same_leaf_race"] = {
        "statuses_sorted": statuses,
        "lane_seq_delta": seq0_after - seq0_before,
        "spl_vault_raw_delta": vault_after - vault_before,
        "sponsor_lamports_debited": sp_before - sp_after,
        "sponsor_wasted_lamports": 0,
        "next_leaf_status": sc_next,
    }
    print("F2 OK:", results["F2_cosigner_same_leaf_race"], flush=True)

    # === F1: Browser deposit race (before sim, after sim) + dropped send blockhash expiry ===
    def inject_race(tx_b64):
        target_lane = extract_target_lane(tx_b64, sol_demo["lanes"])
        assert target_lane is not None, "could not find lane in AS2D tx"
        seq = get_lane_seq(sol_demo["lanes"][target_lane])
        r = send_direct_sol_as2d(keys["racer"], sol_demo, target_lane, seq, amount_units=1, skip_preflight=True)
        assert "result" in r, f"race inject failed: {r}"
        wait_finalized(r["result"])
        return target_lane

    proxy = RaceAndExpiryProxy(PROXY_PORT, RPC_PORT, inject_race)
    proxy_file = gate / "rpc-proxy.url"
    proxy_file.write_text(f"http://127.0.0.1:{PROXY_PORT}")

    rel_cfg = gate / "relayer-sol.json"
    rel_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{SOL_RELAYER_PORT}", "rpc_url": RPC_URL,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID, "mint": sol_demo["mint"], "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": str(keys["payout"].pubkey()), "fee_table": [[1, 37, 37]],
        "recovery_directory": str(gate / "recovery-sol"),
    }, indent=2))
    start_service(bins / "relayer_v2", rel_cfg, SOL_RELAYER_PORT, gate / "relayer-sol.log", health_path="/health")

    dcfg = gate / "demo-sol.json"
    dcfg.write_text(json.dumps({
        "port": SOL_DEMO_PORT, "web": str(web), "run": str(sol_run), "rpc_url_file": str(proxy_file),
        "receipts": str(gate / "receipts"), "relayer": f"127.0.0.1:{SOL_RELAYER_PORT}",
        "public_hosts": ["127.0.0.1"], "setup_binary": str(bins / "setup_v2"), "cluster": "localnet",
        "limits": {"relay_read": [200, 400], "submit": [20, 40], "checkpoint": [20, 40], "rpc": [500, 1000], "send": [50, 100], "receipt": [100, 200]},
    }, indent=2))
    dproc = subprocess.Popen([sys.executable, str(server_py), str(dcfg)], stdout=open(gate / "demo-sol.log", "w"), stderr=subprocess.STDOUT)
    PROCS.append(dproc)
    for _ in range(50):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{SOL_DEMO_PORT}/demo/config.json", timeout=2) as r:
                if r.status == 200:
                    break
        except Exception:
            time.sleep(0.2)

    chrome_bin = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
    _, tab = launch_chrome(chrome_bin, gate / "prof-main", CDP_PORT, gate / "chrome.log")
    connect_page(tab, SOL_DEMO_PORT, test_key, "f1test")

    # F1a: Race lost before simulateTransaction
    with proxy.lock:
        proxy.armed_method = "simulateTransaction"
    res_sim = ui_shield(tab, "0.5")
    assert res_sim.get("error") and "simulation rejected" in res_sim["error"], f"expected sim race err: {res_sim}"
    time.sleep(1.8)
    opfs_sim = read_opfs_deposit_state(tab)
    assert opfs_sim["deposit_submitted"] is None and opfs_sim["deposit_pending"] is None
    res_retry1 = ui_shield(tab, "0.5")
    assert not res_retry1.get("error"), f"F1a retry failed: {res_retry1}"
    bal1 = tab.eval("document.querySelector('#balance-total').textContent")
    assert "0.500 SOL" in bal1, f"unexpected bal1: {bal1}"

    # F1b: Race lost AFTER simulateTransaction passes (before sendTransaction)
    with proxy.lock:
        proxy.armed_method = "sendTransaction"
    res_send = ui_shield(tab, "0.4")
    assert res_send.get("error") and "RPC sendTransaction rejected" in res_send["error"], f"expected send race err: {res_send}"
    time.sleep(1.8)
    opfs_send = read_opfs_deposit_state(tab)
    assert opfs_send["deposit_submitted"] is None, f"F1b deposit-submitted left set: {opfs_send}"
    assert opfs_send["deposit_pending"] is None, f"F1b deposit-pending left set: {opfs_send}"
    res_retry2 = ui_shield(tab, "0.4")
    assert not res_retry2.get("error"), f"F1b retry failed: {res_retry2}"
    bal2 = tab.eval("document.querySelector('#balance-total').textContent")
    assert "0.900 SOL" in bal2, f"unexpected bal2: {bal2}"

    # F1c: Ambiguous HTTP 502 drop on sendTransaction -> retains pending until blockhash expires!
    with proxy.lock:
        proxy.drop_next_send = True
        proxy.block_height_override = None
    res_drop = ui_shield(tab, "0.3")
    assert res_drop.get("error") and "transport failed" in res_drop["error"], f"expected drop err: {res_drop}"
    time.sleep(1.8)
    opfs_drop = read_opfs_deposit_state(tab)
    assert opfs_drop["deposit_submitted"] is not None, f"F1c must retain deposit-submitted on ambiguous drop: {opfs_drop}"
    assert opfs_drop["deposit_pending"] is not None and opfs_drop["deposit_pending"]["lastValidBlockHeight"] is not None, f"F1c must persist lastValidBlockHeight: {opfs_drop}"
    lvh = int(opfs_drop["deposit_pending"]["lastValidBlockHeight"])

    # Before expiry (getBlockHeight == lastValidBlockHeight), retry MUST be blocked.
    with proxy.lock:
        proxy.block_height_override = lvh
    res_blocked = ui_shield(tab, "0.3")
    assert res_blocked.get("error") and "previous shield not yet confirmed" in res_blocked["error"], f"F1c must block before expiry: {res_blocked}"
    time.sleep(1.8)

    # After expiry (getBlockHeight == lastValidBlockHeight + 1), retry clears expired marker and succeeds!
    with proxy.lock:
        proxy.block_height_override = lvh + 1
    res_expired_retry = ui_shield(tab, "0.3")
    assert not res_expired_retry.get("error"), f"F1c retry after blockhash expiry failed: {res_expired_retry}"
    opfs_final = read_opfs_deposit_state(tab)
    assert opfs_final["deposit_submitted"] is None and opfs_final["deposit_pending"] is None
    bal3 = tab.eval("document.querySelector('#balance-total').textContent")
    assert "1.200 SOL" in bal3, f"unexpected bal3 (duplicate or lost deposit?): {bal3}"
    tab.close()

    results["F1_browser_deposit_races_and_expiry"] = {
        "F1a_sim_race_cleared": True,
        "F1a_retry_balance": bal1,
        "F1b_send_race_error": res_send.get("error"),
        "F1b_opfs_after_send_race": opfs_send,
        "F1b_retry_ok": True,
        "F1b_retry_balance": bal2,
        "F1c_drop_error": res_drop.get("error"),
        "F1c_pending_retained_with_lvh": lvh,
        "F1c_blocked_before_expiry": True,
        "F1c_retry_after_expiry_ok": True,
        "F1c_final_opfs": opfs_final,
        "F1c_final_balance": bal3,
    }
    print("F1 OK:", results["F1_browser_deposit_races_and_expiry"], flush=True)

    out_json.write_text(json.dumps(results, indent=2) + "\n")
    print("TEST_F1_F2 COMPLETE!", flush=True)


if __name__ == "__main__":
    main()
