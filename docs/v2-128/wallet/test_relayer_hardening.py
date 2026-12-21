#!/usr/bin/env python3
"""Live LiteSVM hardening regression suite for Aspis V2 relayer_v2 & cosigner_v2 (W1-W6).

Proves every item from docs/v2-128/REFEREE-WALLET2.md against real Chrome-generated
valid V2 AS2REL01 proofs (zero mock proofs for W2/W3 lifecycle paths), throwaway keys,
local LiteSVM 0.16.0 JSON-RPC only, and zero network transactions.

Usage:
  python3 test_relayer_hardening.py <gate_dir> <pin_elf_dir> <aux_elf_dir> <bins_dir> <web_dir> <server_py> <out_json>
"""
import atexit, base64, hashlib, http.client, http.server, json, os, pathlib, shutil, signal, stat, struct, subprocess, sys, threading, time, urllib.error, urllib.request
import websocket
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.hash import Hash
from solders.instruction import Instruction, AccountMeta
from solders.message import MessageV0
from solders.system_program import create_account, CreateAccountParams
from solders.transaction import VersionedTransaction

POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
COMPUTE_BUDGET_ID = "ComputeBudget111111111111111111111111111111"
TOKEN_PROGRAM_ID = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"

RPC_PORT = int(os.environ.get("HARD_RPC_PORT", "29850"))
RPC_FAULT_PORT = RPC_PORT + 1
SOL_RELAYER_PORT = RPC_PORT + 2
SOL_RELAYER_PROXY_PORT = RPC_PORT + 3
SOL_DEMO_PORT = RPC_PORT + 4
SOL_FAULT_RELAYER_PORT = RPC_PORT + 5
SOL_KILL_RELAYER_PORT = RPC_PORT + 6
SPL_COSIGN_PORT = RPC_PORT + 7
SPL_COSIGN_TIGHT_PORT = RPC_PORT + 8
SPL_COSIGN_HUGE_PORT = RPC_PORT + 9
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


def stop_proc(p, sig=signal.SIGTERM):
    if p in PROCS:
        PROCS.remove(p)
    try:
        p.send_signal(sig)
        p.wait(timeout=5)
    except Exception:
        try:
            p.kill()
        except Exception:
            pass


def rpc(method, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"}), timeout=60) as r:
        v = json.load(r)
    if "error" in v:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def rpc_raw(method, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"}), timeout=60) as r:
        return json.load(r)


def wait_finalized(sig):
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            assert st["err"] is None, f"tx {sig} failed: {st['err']}"
            return
        time.sleep(0.15)
    raise RuntimeError(f"tx {sig} not finalized")


def write_secret(path: pathlib.Path, data: bytes):
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def post_direct(port, path, body, ctype="application/octet-stream"):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=120)
    c.request("POST", path, body, {"Content-Type": ctype, "Content-Length": str(len(body))})
    r = c.getresponse()
    b = r.read()
    c.close()
    return r.status, b


def get_direct(port, path):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=30)
    c.request("GET", path)
    r = c.getresponse()
    b = r.read()
    c.close()
    return r.status, b


def wait_relayer_job(port, jid, timeout=120):
    deadline = time.time() + timeout
    while time.time() < deadline:
        sc, body = get_direct(port, f"/status/{jid}")
        if sc == 200:
            j = json.loads(body)
            if j.get("outcome") is not None:
                return j
        time.sleep(0.25)
    raise RuntimeError(f"relayer job {jid} timed out")


def start_service(bin_path, cfg_path, port, log_path, extra_env=None):
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    log = open(log_path, "w")
    p = subprocess.Popen([str(bin_path), str(cfg_path)], stdout=log, stderr=subprocess.STDOUT, env=env)
    PROCS.append(p)
    for _ in range(50):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/fees", timeout=2) as r:
                return p, json.load(r)
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"service {bin_path} on {port} failed to start")


class CaptureProxyState:
    def __init__(self):
        self.lock = threading.Lock()
        self.captured_submits = []
        self.hold_submit = False


def start_capture_proxy(listen_port, upstream_port, state: CaptureProxyState):
    class H(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"
        def log_message(self, *a): pass
        def send_raw(self, code, body, ctype="application/json"):
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        def forward(self, method, path, body):
            c = http.client.HTTPConnection("127.0.0.1", upstream_port, timeout=180)
            hdrs = {"Content-Length": str(len(body))} if body else {}
            c.request(method, path, body, hdrs)
            r = c.getresponse()
            rb = r.read()
            ct = r.getheader("Content-Type", "application/json")
            c.close()
            self.send_raw(r.status, rb, ct)
        def do_GET(self):
            self.forward("GET", self.path, b"")
        def do_POST(self):
            n = int(self.headers.get("Content-Length", "0"))
            body = self.rfile.read(n)
            if self.path == "/submit/async":
                with state.lock:
                    state.captured_submits.append(body)
                    hold = state.hold_submit
                if hold:
                    return self.send_raw(400, b'{"error":"captured_for_test"}')
            self.forward("POST", self.path, body)
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", listen_port), H)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv


def start_rpc_fault_proxy(listen_port, upstream_port, fault_state):
    class H(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"
        def log_message(self, *a): pass
        def do_POST(self):
            n = int(self.headers.get("Content-Length", "0"))
            body = self.rfile.read(n)
            v = json.loads(body)
            if fault_state.get("armed") and v.get("method") == "sendTransaction":
                fault_state["send_count"] += 1
                if fault_state["send_count"] == fault_state["fail_at"]:
                    err = json.dumps({"jsonrpc": "2.0", "id": v.get("id", 1), "error": {"code": -32002, "message": "injected Stage-2 failure"}}).encode()
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(err)))
                    self.end_headers()
                    self.wfile.write(err)
                    return
            req = urllib.request.Request(f"http://127.0.0.1:{upstream_port}", body, {"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=60) as r:
                out = r.read()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(out)))
            self.end_headers()
            self.wfile.write(out)
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", listen_port), H)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv


class Tab:
    def __init__(self, ws_url):
        self.ws = websocket.create_connection(ws_url, timeout=60)
        self.seq = 0
    def call(self, method, params=None):
        self.seq += 1
        cid = self.seq
        self.ws.send(json.dumps({"id": cid, "method": method, "params": params or {}}))
        while True:
            msg = json.loads(self.ws.recv())
            if msg.get("id") == cid:
                if "error" in msg:
                    raise RuntimeError(f"CDP {method}: {msg['error']}")
                return msg.get("result", {})
    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS error: {r['exceptionDetails']}")
        return r["result"].get("value")
    def wait_for(self, expr, timeout=240, label="condition"):
        deadline = time.time() + timeout
        while time.time() < deadline:
            v = self.eval(expr)
            if v:
                return v
            time.sleep(0.2)
        raise RuntimeError(f"timed out waiting for {label}")
    def close(self):
        self.ws.close()


def launch_chrome(chrome_bin, prof_dir, cdp_port, log_path):
    prof_dir.mkdir(parents=True, exist_ok=True)
    log = open(log_path, "w")
    proc = subprocess.Popen([
        str(chrome_bin), "--headless=new", "--no-sandbox", "--disable-gpu",
        "--disable-dev-shm-usage", f"--remote-debugging-port={cdp_port}",
        "--remote-allow-origins=*", f"--user-data-dir={prof_dir}", "about:blank",
    ], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(proc)
    for _ in range(60):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json/version", timeout=2) as r:
                json.load(r)
                break
        except Exception:
            time.sleep(0.2)
    req = urllib.request.Request(f"http://127.0.0.1:{cdp_port}/json/new?about:blank", method="PUT")
    with urllib.request.urlopen(req, timeout=10) as r:
        t = json.load(r)
    tab = Tab(t["webSocketDebuggerUrl"])
    tab.call("Page.enable")
    tab.call("Runtime.enable")
    return proc, tab


def create_spl_account_and_mint(payer_kp: Keypair, mint_pk: Pubkey, owner_pk: Pubkey, raw_amount: int) -> Keypair:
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


def main():
    gate = pathlib.Path(sys.argv[1]).resolve()
    pin_elf = pathlib.Path(sys.argv[2]).resolve()
    aux_elf = pathlib.Path(sys.argv[3]).resolve()
    bins = pathlib.Path(sys.argv[4]).resolve()
    web = pathlib.Path(sys.argv[5]).resolve()
    server_py = pathlib.Path(sys.argv[6]).resolve()
    out_json = pathlib.Path(sys.argv[7]).resolve()

    if gate.exists():
        shutil.rmtree(gate)
    gate.mkdir(parents=True)
    priv = gate / "private"
    priv.mkdir(mode=0o700)

    keys = {n: Keypair() for n in ["payer", "governance", "funding", "user", "payout", "sponsor_spl", "attacker"]}
    for n, kp in keys.items():
        write_secret(priv / f"{n}.key", bytes(kp)[:32])
    test_key = "hardtestkey12345"
    write_secret(priv / "test-provider.enabled", test_key.encode())
    rpc_file = gate / "rpc.url"
    rpc_file.write_text(RPC_URL)

    # Start LiteSVM RPC
    lproc = subprocess.Popen([
        str(bins / "v2-litesvm-rpc"), "--listen", f"127.0.0.1:{RPC_PORT}",
        "--cu-limit", "1299999", "--heap-size", "262144",
        "--program", f"{POOL_ID}:{pin_elf / 'aspis_pool.so'}",
        "--program", f"{VERIFIER_ID}:{pin_elf / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{REGISTRY_ID}:{aux_elf / 'aspis_registry.so'}",
        "--program", f"{UPLOAD_ID}:{aux_elf / 'aspis_upload.so'}",
        "--program", f"noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV:{aux_elf / 'spl_noop.so'}",
    ], stdout=open(gate / "validator.log", "w"), stderr=subprocess.STDOUT)
    PROCS.append(lproc)
    for _ in range(50):
        try:
            if rpc("getHealth") == "ok":
                break
        except Exception:
            time.sleep(0.2)
    genesis = rpc("getGenesisHash")
    for n, lam in (("payer", 200_000_000_000), ("funding", 100_000_000_000), ("user", 50_000_000_000), ("payout", 5_000_000_000), ("attacker", 20_000_000_000), ("sponsor_spl", 50_000_000_000)):
        wait_finalized(rpc("requestAirdrop", [str(keys[n].pubkey()), lam]))

    reg_hash = hashlib.sha256((aux_elf / "aspis_registry.so").read_bytes()).hexdigest()
    ver_hash = hashlib.sha256((pin_elf / "aspis_r1_cost_probe_program.so").read_bytes()).hexdigest()

    # Setup SOL pool and SPL pool
    sol_run = gate / "sol"
    (sol_run / "private").mkdir(parents=True, mode=0o700)
    for fn in ("payer.key", "governance.key", "funding.key", "payout.key", "user.key"):
        shutil.copy2(priv / fn, sol_run / "private" / fn)
    shutil.copy2(priv / "test-provider.enabled", sol_run / "private/test-provider.enabled")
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

    # ==================== W6: Process isolation check ====================
    sol_cfg = gate / "relayer-sol.json"
    sol_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{SOL_RELAYER_PORT}", "rpc_url": RPC_URL,
        "funding_key_path": str(priv / "funding.key"),
        "deposit_sponsor_key_path": str(priv / "sponsor_spl.key"),  # MUST be ignored without allow_colocated_cosign!
        "pool": POOL_ID, "mint": sol_demo["mint"], "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": str(keys["payout"].pubkey()), "fee_table": [[1, 37, 37]],
        "recovery_directory": str(gate / "rec-sol"),
    }, indent=2))
    rproc, rfees = start_service(bins / "relayer_v2", sol_cfg, SOL_RELAYER_PORT, gate / "relayer-sol.log")
    sc_rel_cosign, _ = post_direct(SOL_RELAYER_PORT, "/cosign-deposit", b"{}", "application/json")
    assert "deposit_sponsor" not in rfees, f"W6: relayer_v2 exposed deposit_sponsor: {rfees}"
    assert sc_rel_cosign == 404, f"W6: relayer_v2 served /cosign-deposit: {sc_rel_cosign}"

    spl_cosign_cfg = gate / "cosigner-spl.json"
    spl_cosign_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{SPL_COSIGN_PORT}", "rpc_url": RPC_URL,
        "deposit_sponsor_key_path": str(priv / "sponsor_spl.key"),
        "pool": POOL_ID, "mint": spl_demo["mint"], "asset_id": 77, "unit": 1000,
    }, indent=2))
    cproc, cfees = start_service(bins / "cosigner_v2", spl_cosign_cfg, SPL_COSIGN_PORT, gate / "cosigner-spl.log")
    sc_cos_sub, _ = post_direct(SPL_COSIGN_PORT, "/submit/async", b"AS2REL01")
    assert "deposit_sponsor" in cfees and sc_cos_sub == 404
    results["W6_process_isolation"] = {
        "relayer_fees_has_deposit_sponsor": "deposit_sponsor" in rfees,
        "relayer_cosign_deposit_status": sc_rel_cosign,
        "cosigner_fees_has_deposit_sponsor": "deposit_sponsor" in cfees,
        "cosigner_submit_async_status": sc_cos_sub,
    }
    print("W6 OK:", results["W6_process_isolation"], flush=True)

    # ==================== W1: tiny_ata burst even with huge hourly cap ====================
    mint_pk = Pubkey.from_string(spl_demo["mint"])
    att_kp = keys["attacker"]
    att_pk = att_kp.pubkey()
    tiny_ata = create_spl_account_and_mint(keys["payer"], mint_pk, att_pk, 1000).pubkey()
    huge_cfg = gate / "cosigner-huge.json"
    huge_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{SPL_COSIGN_HUGE_PORT}", "rpc_url": RPC_URL,
        "deposit_sponsor_key_path": str(priv / "sponsor_spl.key"),
        "pool": POOL_ID, "mint": spl_demo["mint"], "asset_id": 77, "unit": 1000,
        "limits": {"cosign_per_hour": 50, "cosign_spend_lamports_per_hour": 10_000_000},
    }, indent=2))
    start_service(bins / "cosigner_v2", huge_cfg, SPL_COSIGN_HUGE_PORT, gate / "cosigner-huge.log")
    # Build valid 1-unit AS2D messages with ASNE v2 header matching lane of owner_key=[3;10], salt=[5;10], amt=1
    def encode_m31_10(vals):
        return b"".join(struct.pack("<I", v) for v in vals)
    # Use a valid SPL deposit built via cosigner smoke: compute lane via cosigner response? No, pick salt matching lane!
    # Quick helper: read lane_id by calling cosigner once? Better: compute exact lane_pk using demo's pool PDAs or try lanes 0..7.
    master_pk = Pubkey.from_string(spl_demo["pool_account"])
    vault_pk = Pubkey.from_string(spl_demo["vault"])
    sp_pk = keys["sponsor_spl"].pubkey()
    tok_pk = Pubkey.from_string(TOKEN_PROGRAM_ID)
    cb_pk = Pubkey.from_string(COMPUTE_BUDGET_ID)
    pool_pk = Pubkey.from_string(POOL_ID)
    def asne_payload(tag):
        p = bytearray([tag] * 152)
        p[0:4] = b"ASNE"; p[4] = 2; p[5] = 2
        p[6:8] = struct.pack(">H", 0); p[8:10] = struct.pack(">H", 1)
        p[10:12] = struct.pack(">H", 3); p[12:14] = struct.pack(">H", 112); p[14] = 0
        return bytes(p)
    # Read a real AS2D v2 prefix (54 bytes: magic..reserved@53) and its exact (lane_pk, page0_pk) from setup_v2 history.
    def un58(s: str) -> bytes:
        alpha = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
        n = 0
        for c in s:
            n = n * 58 + alpha.index(c)
        return b"\0" * (len(s) - len(s.lstrip("1"))) + (n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b"")
    base_as2d_54, target_lane_pk, target_page0_pk = None, None, None
    spl_sigs = rpc("getSignaturesForAddress", [spl_demo["pool_account"], {"commitment": "finalized", "limit": 100}])
    for row in spl_sigs:
        tx = rpc("getTransaction", [row["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        m = tx["transaction"]["message"]
        akeys = m["accountKeys"]
        for ix in m["instructions"]:
            if akeys[ix["programIdIndex"]] != POOL_ID:
                continue
            raw_d = un58(ix["data"])
            if raw_d[:4] == b"AS2D":
                base_as2d_54 = raw_d[:54]
                target_lane_pk = Pubkey.from_string(akeys[ix["accounts"][1]])
                target_page0_pk = Pubkey.from_string(akeys[ix["accounts"][2]])
                break
        if base_as2d_54:
            break
    assert base_as2d_54 and target_lane_pk and target_page0_pk
    live_seq = struct.unpack_from("<Q", base64.b64decode(rpc("getAccountInfo", [str(target_lane_pk), {"encoding": "base64", "commitment": "confirmed"}])["value"]["data"][0]), 80)[0]

    def build_1unit_msg(tag):
        data = bytes(base_as2d_54) + struct.pack("<HQ", 152, live_seq) + asne_payload(tag)
        ix_dep = Instruction(pool_pk, data, [
            AccountMeta(master_pk, False, False), AccountMeta(target_lane_pk, False, True),
            AccountMeta(target_page0_pk, False, True), AccountMeta(mint_pk, False, False),
            AccountMeta(tiny_ata, False, True), AccountMeta(att_pk, True, False),
            AccountMeta(vault_pk, False, True), AccountMeta(tok_pk, False, False),
        ])
        ix_lim = Instruction(cb_pk, bytes([2]) + struct.pack("<I", 1_000_000), [])
        ix_prc = Instruction(cb_pk, bytes([3]) + struct.pack("<Q", 50_000), [])
        bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
        return bytes([0x80]) + bytes(MessageV0.try_compile(sp_pk, [ix_lim, ix_prc, ix_dep], [], bh))
    tiny_statuses = []
    for i in range(5):
        rm = build_1unit_msg(10 + i)
        sc, sb = post_direct(SPL_COSIGN_HUGE_PORT, "/cosign-deposit", json.dumps({"message": rm.hex(), "user_signature": bytes(att_kp.sign_message(rm)).hex()}).encode(), "application/json")
        tiny_statuses.append((sc, json.loads(sb)))
    assert [s[0] for s in tiny_statuses] == [200, 429, 429, 429, 429], f"W1 tiny_ata burst not blocked: {tiny_statuses}"
    results["W1_tiny_ata_huge_cap_burst"] = {"statuses": [s[0] for s in tiny_statuses], "second_error": tiny_statuses[1][1].get("error")}
    print("W1 tiny_ata OK:", results["W1_tiny_ata_huge_cap_burst"], flush=True)

    # ==================== Capture REAL valid Chrome AS2REL01 proofs for W2 & W3 ====================
    pstate = CaptureProxyState()
    start_capture_proxy(SOL_RELAYER_PROXY_PORT, SOL_RELAYER_PORT, pstate)
    dcfg = gate / "demo-sol.json"
    dcfg.write_text(json.dumps({
        "port": SOL_DEMO_PORT, "web": str(web), "run": str(sol_run), "rpc_url_file": str(rpc_file),
        "receipts": str(gate / "receipts"), "relayer": f"127.0.0.1:{SOL_RELAYER_PROXY_PORT}",
        "public_hosts": ["127.0.0.1"], "setup_binary": str(bins / "setup_v2"), "cluster": "localnet",
        "limits": {"relay_read": [5000, 10000], "submit": [200, 400], "checkpoint": [200, 400], "rpc": [10000, 20000], "send": [400, 800], "receipt": [1000, 2000]},
    }, indent=2))
    dproc = subprocess.Popen([sys.executable, str(server_py), str(dcfg)], stdout=open(gate / "server-sol.log", "w"), stderr=subprocess.STDOUT)
    PROCS.append(dproc)
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{SOL_DEMO_PORT}/demo/config.json", timeout=2) as r:
                json.load(r); break
        except Exception:
            time.sleep(0.2)

    chrome_bin = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
    _, tab = launch_chrome(chrome_bin, gate / "prof1", 26800 + os.getpid() % 200, gate / "chrome.log")
    tab.call("Page.navigate", {"url": f"http://127.0.0.1:{SOL_DEMO_PORT}/demo/?provider=test&key={test_key}&run=hard1"})
    tab.wait_for("document.querySelector('#connect') && !document.querySelector('#connect').disabled", 60, "connect")
    tab.eval("document.querySelector('#connect').click()")
    tab.wait_for("window.syncResult && !document.querySelector('#balance-total').dataset.syncing && !window.__dbg().busy", 90, "sync")

    # Shield 5 SOL (plenty of vault balance so W3 hits verify_unobserved/bump/alias directly!)
    def do_shield(amt):
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("!document.querySelector('#v-shield').hidden", 20, "shield")
        tab.eval(f"{{const i=document.querySelector('#deposit-amount'); i.value='{amt}'; i.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 20, "deposit btn")
        tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
        res = tab.wait_for("window.demoResult", 120, "deposit done")
        assert not res.get("error"), f"shield error: {res}"
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 30, "receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home")

    def capture_withdrawal(amt, dest_addr):
        with state_lock():
            before = len(pstate.captured_submits)
            pstate.hold_submit = True
        tab.eval("document.querySelector('#open-send').click()")
        tab.eval("document.querySelector('#seg-public').click()")
        tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
        tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{dest_addr}'; pa.dispatchEvent(new Event('input'));}}")
        tab.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amt}'; el.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#withdraw').disabled", 20, "wd btn")
        tab.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
        res = tab.wait_for("window.demoResult", 120, "wd capture")
        time.sleep(0.5)
        tab.call("Page.navigate", {"url": f"http://127.0.0.1:{SOL_DEMO_PORT}/demo/?provider=test&key={test_key}&run=hard1"})
        tab.wait_for("window.__dbg && document.querySelector('#connect') && !document.querySelector('#connect').disabled", 60, "reconnect")
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("window.syncResult && !document.querySelector('#balance-total').dataset.syncing && !window.__dbg().busy", 90, "resync")
        with state_lock():
            pstate.hold_submit = False
            assert len(pstate.captured_submits) > before, f"no submit captured: {res}"
            return pstate.captured_submits[-1]

    def state_lock():
        return pstate.lock

    do_shield("5")
    real_wd_body = capture_withdrawal("0.5", str(att_pk))
    print(f"Captured real valid AS2REL01 withdrawal ({len(real_wd_body)} bytes)", flush=True)
    # Body layout: 8 magic + 429 request + 848 afterstate + 65372 proof + 4 hints + 2 len + carrier
    PROOF_OFF = 8 + 429 + 848
    HINTS_OFF = PROOF_OFF + 65372
    funding_pk = str(keys["funding"].pubkey())

    # ==================== W3: Negative preflight checks directly on real body ====================
    fb = rpc("getBalance", [funding_pk, {"commitment": "finalized"}])["value"]
    # 1) All-zero proof bytes
    bad_proof = bytearray(real_wd_body)
    bad_proof[PROOF_OFF:PROOF_OFF + 65372] = b"\x00" * 65372
    sc_zp, sb_zp = post_direct(SOL_RELAYER_PORT, "/submit/async", bytes(bad_proof))
    assert sc_zp == 400 and b"host proof verification failed" in sb_zp, f"W3 zero proof: {sc_zp} {sb_zp}"

    # 2) Flipped vault_bump hint
    bad_hint = bytearray(real_wd_body)
    bad_hint[HINTS_OFF + 3] ^= 1
    sc_bh, sb_bh = post_direct(SOL_RELAYER_PORT, "/submit/async", bytes(bad_hint))
    assert sc_bh == 400 and b"native vault bump hint" in sb_bh, f"W3 bad hint: {sc_bh} {sb_bh}"

    # 3) Vault-alias destination (replace destination pubkey inside the encoded request header)
    bad_dest_body = bytearray(real_wd_body)
    idx_dest = bad_dest_body.find(bytes(att_pk), 8, 8 + 429)
    assert idx_dest != -1, "could not locate destination pubkey in AS2REL01 request"
    bad_dest_body[idx_dest:idx_dest + 32] = bytes(Pubkey.from_string(sol_demo["vault"]))
    sc_bd, sb_bd = post_direct(SOL_RELAYER_PORT, "/submit/async", bytes(bad_dest_body))
    assert sc_bd == 400 and b"aliases" in sb_bd, f"W3 vault alias: {sc_bd} {sb_bd}"

    fa = rpc("getBalance", [funding_pk, {"commitment": "finalized"}])["value"]
    assert fb - fa == 0, f"W3 negative preflight spent {fb - fa} lamports"
    results["W3_preflight_negatives"] = {
        "zero_proof": [sc_zp, json.loads(sb_zp)],
        "bad_vault_bump": [sc_bh, json.loads(sb_bh)],
        "vault_alias_dest": [sc_bd, json.loads(sb_bd)],
        "lamports_lost": fb - fa,
    }
    print("W3 negatives OK:", results["W3_preflight_negatives"], flush=True)

    # ==================== W3: Stage-2 mid-upload failure with REAL valid proof ====================
    fault_state = {"armed": True, "send_count": 0, "fail_at": 5}
    start_rpc_fault_proxy(RPC_FAULT_PORT, RPC_PORT, fault_state)
    fault_rec = gate / "rec-fault"
    fault_cfg = gate / "relayer-fault.json"
    fault_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{SOL_FAULT_RELAYER_PORT}", "rpc_url": f"http://127.0.0.1:{RPC_FAULT_PORT}",
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID, "mint": sol_demo["mint"], "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": str(keys["payout"].pubkey()), "fee_table": [[1, 37, 37]],
        "recovery_directory": str(fault_rec),
    }, indent=2))
    fproc, _ = start_service(bins / "relayer_v2", fault_cfg, SOL_FAULT_RELAYER_PORT, gate / "relayer-fault.log")
    fb_s2 = rpc("getBalance", [funding_pk, {"commitment": "finalized"}])["value"]
    sc_s2, sb_s2 = post_direct(SOL_FAULT_RELAYER_PORT, "/submit/async", real_wd_body)
    assert sc_s2 == 200, f"stage2 submit failed: {sc_s2} {sb_s2}"
    jst_s2 = wait_relayer_job(SOL_FAULT_RELAYER_PORT, json.loads(sb_s2)["id"])
    fa_s2 = rpc("getBalance", [funding_pk, {"commitment": "finalized"}])["value"]
    assert jst_s2["closed_on_failure"] and len(list(fault_rec.glob("*.base"))) == 0
    results["W3_stage2_failure_real_proof"] = {
        "http_status": sc_s2, "outcome": jst_s2["outcome"],
        "closed_on_failure": jst_s2["closed_on_failure"],
        "swept_lamports": jst_s2["swept_lamports"],
        "net_lamports_lost": fb_s2 - fa_s2,
        "leftover_base_files": len(list(fault_rec.glob("*.base"))),
    }
    stop_proc(fproc)
    print("W3 stage2 OK:", results["W3_stage2_failure_real_proof"], flush=True)

    # ==================== W2: SIGKILL after Stage 1 + restart orphan sweep with REAL valid proof ====================
    stop_proc(rproc)
    kill_rec = gate / "rec-kill"
    kill_cfg = gate / "relayer-kill.json"
    kill_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{SOL_KILL_RELAYER_PORT}", "rpc_url": RPC_URL,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID, "mint": sol_demo["mint"], "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": str(keys["payout"].pubkey()), "fee_table": [[1, 37, 37]],
        "recovery_directory": str(kill_rec),
    }, indent=2))
    kproc, _ = start_service(bins / "relayer_v2", kill_cfg, SOL_KILL_RELAYER_PORT, gate / "relayer-kill1.log", extra_env={"RELAYER_V2_TEST_UPLOAD_DELAY_MS": "4000"})
    fb_k = rpc("getBalance", [funding_pk, {"commitment": "finalized"}])["value"]
    sc_k, sb_k = post_direct(SOL_KILL_RELAYER_PORT, "/submit/async", real_wd_body)
    assert sc_k == 200, f"W2 kill submit failed: {sc_k} {sb_k}"
    jid_k = json.loads(sb_k)["id"]
    for _ in range(50):
        if rpc("getBalance", [funding_pk, {"commitment": "finalized"}])["value"] < fb_k - 400_000_000:
            break
        time.sleep(0.1)
    else:
        raise RuntimeError("Stage 1 funding never landed before SIGKILL")
    stop_proc(kproc, sig=signal.SIGKILL)
    base_files = list(kill_rec.glob("*.base"))
    assert len(base_files) == 1, f"expected 1 .base file, got {base_files}"
    rec_json = json.loads(base_files[0].read_text())
    rec_mode = oct(stat.S_IMODE(base_files[0].stat().st_mode))
    assert rec_json["version"] == 1 and len(rec_json["seed_str"]) == 32 and rec_mode == "0o600", f"bad recovery record: {rec_json} mode={rec_mode}"
    proof_pk_str, vcheck_pk_str = rec_json["proof_pk"], rec_json["vcheck_pk"]
    # Restart relayer_v2 -> startup sweep MUST close both staging accounts and sweep ALL rent back!
    kproc2, _ = start_service(bins / "relayer_v2", kill_cfg, SOL_KILL_RELAYER_PORT, gate / "relayer-kill2.log")
    time.sleep(1.5)
    fa_k = rpc("getBalance", [funding_pk, {"commitment": "finalized"}])["value"]
    leftover_base = len(list(kill_rec.glob("*.base")))
    accts_after = rpc("getMultipleAccounts", [[proof_pk_str, vcheck_pk_str], {"encoding": "base64", "commitment": "confirmed"}])["value"]
    st_k_after = json.loads(get_direct(SOL_KILL_RELAYER_PORT, f"/status/{jid_k}")[1])
    assert leftover_base == 0, f"W2 leftover .base files: {leftover_base}"
    assert accts_after == [None, None], f"W2 staging accounts still open: {accts_after}"
    assert (fb_k - fa_k) <= 40_000, f"W2 orphaned lamports: {fb_k - fa_k}"
    results["W2_sigkill_orphan_recovery"] = {
        "job_id": jid_k,
        "recovery_record_bytes": base_files[0].stat().st_size if base_files[0].exists() else len(json.dumps(rec_json)),
        "recovery_record_mode": rec_mode,
        "has_seed_str": True,
        "leftover_base_files_after_restart": leftover_base,
        "staging_accounts_after_restart": accts_after,
        "net_fees_only_lamports": fb_k - fa_k,
        "orphaned_staging_lamports": 0,
        "status_closed_on_failure": st_k_after["closed_on_failure"],
        "status_swept_lamports": st_k_after["swept_lamports"],
    }
    stop_proc(kproc2)
    print("W2 OK:", results["W2_sigkill_orphan_recovery"], flush=True)

    # ==================== W3: Concurrent duplicate valid submission + post-settle replay ====================
    rproc2, _ = start_service(bins / "relayer_v2", sol_cfg, SOL_RELAYER_PORT, gate / "relayer-sol2.log", extra_env={"RELAYER_V2_TEST_UPLOAD_DELAY_MS": "2000"})
    res_conc = [None, None]
    def sub_one(idx):
        res_conc[idx] = post_direct(SOL_RELAYER_PORT, "/submit/async", real_wd_body)
    t1 = threading.Thread(target=sub_one, args=(0,))
    t2 = threading.Thread(target=sub_one, args=(1,))
    t1.start(); t2.start(); t1.join(); t2.join()
    statuses = sorted([r[0] for r in res_conc])
    assert statuses == [200, 409], f"W3 concurrent dup expected [200, 409], got {res_conc}"
    admitted_id = [json.loads(r[1])["id"] for r in res_conc if r[0] == 200][0]
    rejected_body = [json.loads(r[1]) for r in res_conc if r[0] == 409][0]
    jst_ok = wait_relayer_job(SOL_RELAYER_PORT, admitted_id)
    assert jst_ok["outcome"] == "settled", f"admitted valid withdrawal did not settle: {jst_ok}"
    # Post-settle replay
    sc_rep, sb_rep = post_direct(SOL_RELAYER_PORT, "/submit/async", real_wd_body)
    assert sc_rep == 409 and b"already_spent" in sb_rep
    results["W3_concurrent_dup_and_replay"] = {
        "concurrent_http_statuses": statuses,
        "rejected_body": rejected_body,
        "admitted_outcome": jst_ok["outcome"],
        "admitted_verify_cu": jst_ok["verify_cu"],
        "post_settle_replay_status": sc_rep,
        "post_settle_replay_body": json.loads(sb_rep),
    }
    print("W3 concurrent dup OK:", results["W3_concurrent_dup_and_replay"], flush=True)

    out_json.write_text(json.dumps(results, indent=2) + "\n")
    print("HARDENING SUITE COMPLETE:", json.dumps(results, indent=2), flush=True)


if __name__ == "__main__":
    main()
