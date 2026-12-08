#!/usr/bin/env python3
"""Local gate for native-SOL Aspis demo page, relayer, and setup_sol.

Runs on the build host in an isolated temporary directory with unused ports:
- Preloads the 4 pinned ELFs (verifying SHA-256 hashes against PIN-RECORD.md) + spl_noop
- Starts solana-test-validator
- Tests setup_sol --plan, setup_sol setup, idempotent --plan, and wrong-genesis refusal
- Starts relayer + demo_server.py
- Drives headless Chromium over CDP:
  1. Disclosure sentence & zero USDC/quick-prover text check
  2. Shield 1.000 SOL (1 wallet signature)
  3. Refusals (0.0005 SOL, 0 SOL, native vault dest, relayer payout dest, program account dest)
  4. Private send 0.200 SOL to Wallet 2; Wallet 2 scans and sees 0.200 SOL
  5. Public send 0.100 SOL to a fresh 0-lamport SOL address (no token account)
  6. Two concurrent payments at the same time (Main tab + Wallet 2 tab)
  7. Restart relayer, then run 2 more payments (6 total relayed payments)
- On-chain audit:
  - User pubkey appears in ZERO relayer transactions
  - Vault lamports == rent_min(0) + sum(unspent notes) * 10^6
  - Relayer real cost per payment (fees, marker rent, checkpoint rent, amortized page rent) vs 0.002 SOL fee
"""
import atexit, base64, concurrent.futures, hashlib, json, os, pathlib, shutil, signal, struct, subprocess, sys, time, urllib.error, urllib.request
import websocket
from solders.keypair import Keypair
from solders.pubkey import Pubkey

PIN_HASHES = {
    "aspis_pool.so": "093ce4c23662f16e0576ecbab302db63822723139e62ddb7bbceb20fac017cc4",
    "aspis_r1_cost_probe_program.so": "a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61",
    "aspis_registry.so": "7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab",
    "aspis_upload.so": "9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874",
}
POOL_ID = "4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1"
REGISTRY_ID = "9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q"
VERIFIER_ID = "EEw9HFDbfkenXE4KzrjMgWbofZbeMcdM4Lxr8GmL5GsQ"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
LOADER_V3 = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
BPF_LOADER_2 = "BPFLoader2111111111111111111111111111111111"

RPC_PORT = int(os.environ.get("GATE_RPC_PORT", "18899"))
FAUCET_PORT = int(os.environ.get("GATE_FAUCET_PORT", "19900"))
GOSSIP_PORT = int(os.environ.get("GATE_GOSSIP_PORT", "18001"))
RELAYER_PORT = int(os.environ.get("GATE_RELAYER_PORT", "18791"))
DEMO_PORT = int(os.environ.get("GATE_DEMO_PORT", "18790"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"
DEMO_URL = f"http://127.0.0.1:{DEMO_PORT}"

GATE_DIR = pathlib.Path(sys.argv[1]).resolve()
ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
NOOP_SO = pathlib.Path(sys.argv[3]).resolve()
BIN_DIR = pathlib.Path(sys.argv[4]).resolve()
SRC_DIR = pathlib.Path(sys.argv[5]).resolve()

PROCS = []
def cleanup():
    for p in reversed(PROCS):
        try:
            p.terminate()
            p.wait(timeout=5)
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
        raise RuntimeError(f"RPC {method} error: {v['error']}")
    return v["result"]

def write_secret(path: pathlib.Path, data: bytes):
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)

def write_loader_v3_accounts(acct_dir: pathlib.Path, prog_id_str: str, elf_bytes: bytes):
    prog_id = Pubkey.from_string(prog_id_str)
    pd_pda, _ = Pubkey.find_program_address([bytes(prog_id)], LOADER_V3)
    prog_data = struct.pack("<I", 2) + bytes(pd_pda)
    # UpgradeableLoaderState::ProgramData: tag=3 (u32), slot=0 (u64), Option<Pubkey>::None (1 byte 0 + 32 zero pad) = 45 bytes
    pd_header = struct.pack("<IQ", 3, 0) + b"\x00" + (b"\x00" * 32)
    pd_bytes = pd_header + elf_bytes
    for key, data, exe, lamports in [
        (prog_id_str, prog_data, True, 10_000_000),
        (str(pd_pda), pd_bytes, False, max(10_000_000, len(pd_bytes) * 10_000)),
    ]:
        acct = {
            "pubkey": key,
            "account": {
                "lamports": lamports,
                "data": [base64.b64encode(data).decode(), "base64"],
                "owner": str(LOADER_V3),
                "executable": exe,
                "rentEpoch": 0,
                "space": len(data),
            },
        }
        (acct_dir / f"{key}.json").write_text(json.dumps(acct))

def write_bpf2_account(acct_dir: pathlib.Path, prog_id_str: str, elf_bytes: bytes):
    acct = {
        "pubkey": prog_id_str,
        "account": {
            "lamports": max(10_000_000, len(elf_bytes) * 10_000),
            "data": [base64.b64encode(elf_bytes).decode(), "base64"],
            "owner": BPF_LOADER_2,
            "executable": True,
            "rentEpoch": 0,
            "space": len(elf_bytes),
        },
    }
    (acct_dir / f"{prog_id_str}.json").write_text(json.dumps(acct))

def wait_finalized(sig):
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            assert st["err"] is None, f"tx {sig} failed: {st['err']}"
            return
        time.sleep(0.3)
    raise RuntimeError(f"tx {sig} not finalized")

class CdpTab:
    def __init__(self, ws_url):
        self.ws = websocket.create_connection(ws_url, timeout=900, suppress_origin=True)
        self.seq = 0
        self.exceptions = []
        self.call("Runtime.enable")
        self.call("Page.enable")
    def call(self, method, params=None):
        self.seq += 1
        sid = self.seq
        self.ws.send(json.dumps({"id": sid, "method": method, "params": params or {}}))
        while True:
            v = json.loads(self.ws.recv())
            if v.get("method") == "Runtime.exceptionThrown":
                self.exceptions.append(v["params"]["exceptionDetails"])
                print("PAGE EXCEPTION:", json.dumps(v["params"]["exceptionDetails"])[:300], flush=True)
            if v.get("id") == sid:
                if "error" in v:
                    raise RuntimeError(f"CDP {method} error: {v['error']}")
                return v["result"]
    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")
    def wait_for(self, expr, timeout=180, label="condition"):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            v = self.eval(expr)
            if v:
                return v
            time.sleep(0.25)
        raise RuntimeError(f"timeout waiting for {label}")
    def close(self):
        try: self.ws.close()
        except Exception: pass

def main():
    if GATE_DIR.exists():
        shutil.rmtree(GATE_DIR)
    GATE_DIR.mkdir(parents=True)
    acct_dir = GATE_DIR / "accounts"
    acct_dir.mkdir()
    run_dir = GATE_DIR / "run"
    priv_dir = run_dir / "private"
    pub_dir = run_dir / "public"
    rec_dir = priv_dir / "relay-recovery"
    receipts_dir = GATE_DIR / "receipts"
    priv_dir.mkdir(mode=0o700, parents=True)
    pub_dir.mkdir(parents=True)
    rec_dir.mkdir(mode=0o700, parents=True)
    receipts_dir.mkdir(mode=0o700, parents=True)

    # 1. Verify 4 pin ELFs and write preloaded accounts
    elf_map = [
        ("aspis_pool.so", POOL_ID),
        ("aspis_registry.so", REGISTRY_ID),
        ("aspis_r1_cost_probe_program.so", VERIFIER_ID),
        ("aspis_upload.so", UPLOAD_ID),
    ]
    for fname, pid in elf_map:
        raw = (ELF_DIR / fname).read_bytes()
        h = hashlib.sha256(raw).hexdigest()
        assert h == PIN_HASHES[fname], f"{fname} hash mismatch: {h} != {PIN_HASHES[fname]}"
        write_loader_v3_accounts(acct_dir, pid, raw)
    write_bpf2_account(acct_dir, NOOP_ID, NOOP_SO.read_bytes())
    print("STEP 1 OK: verified all 4 pin ELF SHA-256 hashes and prepared loader-v3 accounts", flush=True)

    # 2. Generate fresh test keys in temporary private dir
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user", "fresh1", "fresh2", "fresh3"):
        seed = os.urandom(32)
        write_secret(priv_dir / f"{name}.key", seed)
        kp = Keypair.from_seed(seed)
        keys[name] = kp
    test_provider_key = base64.urlsafe_b64encode(os.urandom(18)).decode().rstrip("=")
    write_secret(priv_dir / "test-provider.enabled", test_provider_key.encode())
    rpc_file = GATE_DIR / "rpc-url"
    rpc_file.write_text(RPC_URL + "\n")

    # 3. Start solana-test-validator
    val_cmd = [
        shutil.which("solana-test-validator") or str(pathlib.Path.home() / ".local/share/solana/install/active_release/bin/solana-test-validator"),
        "--reset",
        "--ledger", str(GATE_DIR / "ledger"),
        "--rpc-port", str(RPC_PORT),
        "--faucet-port", str(FAUCET_PORT),
        "--gossip-port", str(GOSSIP_PORT),
        "--bind-address", "127.0.0.1",
        "--dynamic-port-range", "18010-18050",
        "--ticks-per-slot", "8",
        "--limit-ledger-size", "50000",
        "--account-dir", str(acct_dir),
        "--quiet",
    ]
    val_log = open(GATE_DIR / "validator.log", "w")
    PROCS.append(subprocess.Popen(val_cmd, stdout=val_log, stderr=subprocess.STDOUT))
    for _ in range(120):
        try:
            if rpc("getHealth") == "ok":
                break
        except Exception:
            time.sleep(0.5)
    else:
        raise RuntimeError("validator did not become healthy")
    genesis = rpc("getGenesisHash")
    print(f"STEP 2 OK: local validator healthy on {RPC_URL}, genesis={genesis}", flush=True)

    # Airdrop to payer, funding, user (payout & fresh1..3 stay at 0 lamports!)
    for name, sol in [("payer", 20), ("funding", 20), ("user", 20)]:
        sig = rpc("requestAirdrop", [str(keys[name].pubkey()), sol * 10**9])
        wait_finalized(sig)
    rent_min_0 = rpc("getMinimumBalanceForRentExemption", [0])
    print(f"STEP 3 OK: airdropped SOL to payer/funding/user; rent_min(0)={rent_min_0}", flush=True)

    # 4. Test setup_sol: wrong-genesis refusal, --plan, live setup, idempotent --plan
    setup_bin = str(BIN_DIR / "setup_sol")
    wrong = subprocess.run(
        [setup_bin, "setup", "--plan", "--rpc", RPC_URL, "--expected-genesis", "11111111111111111111111111111111"],
        capture_output=True, text=True,
    )
    assert wrong.returncode != 0 and "genesis mismatch" in wrong.stderr, f"expected genesis refusal: {wrong.stderr}"

    plan1 = subprocess.run(
        [setup_bin, "setup", "--plan", "--rpc", RPC_URL, "--key-dir", str(priv_dir),
         "--expected-genesis", genesis, "--activation-delay", "25"],
        check=True, capture_output=True, text=True,
    )
    assert "PLAN tx [registry-init]" in plan1.stdout and "PLAN tx [pool-init]" in plan1.stdout and "PLAN tx [provision-7]" in plan1.stdout
    (GATE_DIR / "setup-plan-before.txt").write_text(plan1.stdout)

    setup_run = subprocess.run(
        [setup_bin, "setup", "--rpc", RPC_URL, "--key-dir", str(priv_dir), "--record-dir", str(pub_dir),
         "--expected-genesis", genesis, "--activation-delay", "25"],
        capture_output=True, text=True,
    )
    if setup_run.returncode != 0:
        print("SETUP STDOUT:", setup_run.stdout, flush=True)
        print("SETUP STDERR:", setup_run.stderr, flush=True)
        raise RuntimeError(f"setup_sol failed with code {setup_run.returncode}")
    (GATE_DIR / "setup-run.txt").write_text(setup_run.stdout)

    plan2 = subprocess.run(
        [setup_bin, "setup", "--plan", "--rpc", RPC_URL, "--key-dir", str(priv_dir),
         "--expected-genesis", genesis, "--activation-delay", "25"],
        check=True, capture_output=True, text=True,
    )
    assert "PLAN total_estimated_lamports=0" in plan2.stdout, f"not idempotent:\n{plan2.stdout}"
    (GATE_DIR / "setup-plan-after.txt").write_text(plan2.stdout)
    demo = json.loads((pub_dir / "demo.json").read_text())
    vault_pk = demo["vault"]
    print(f"STEP 4 OK: setup_sol --plan, setup, idempotency, and genesis check passed; vault={vault_pk}", flush=True)

    # 5. Start relayer + demo_server.py
    relayer_cfg = GATE_DIR / "relayer.json"
    relayer_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{RELAYER_PORT}",
        "rpc_url": RPC_URL,
        "funding_key_path": str(priv_dir / "funding.key"),
        "recovery_directory": str(rec_dir),
        "pool": POOL_ID,
        "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID,
        "upload_program": UPLOAD_ID,
        "payout_account": str(keys["payout"].pubkey()),
        "fee_table": [[77, 2, 2]],
        "max_in_flight": 4,
        "limits": {
            "submit_per_hour": 50,
            "spend_lamports_per_hour": 500_000_000,
        },
    }, indent=2))

    def start_relayer(tag):
        log = open(GATE_DIR / f"relayer-{tag}.log", "w")
        p = subprocess.Popen([str(BIN_DIR / "relayer"), str(relayer_cfg)], stdout=log, stderr=subprocess.STDOUT)
        PROCS.append(p)
        for _ in range(40):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{RELAYER_PORT}/fees", timeout=2) as r:
                    return p, json.load(r)
            except Exception:
                time.sleep(0.2)
        raise RuntimeError("relayer did not start")

    relayer_proc, fees_json = start_relayer("1")
    assert fees_json["payout_account"] == str(keys["payout"].pubkey())
    assert fees_json["fee_table"] == [[77, 2, 2]]
    assert "payout_token_account" not in fees_json and "deposit_fee_payer" not in fees_json
    for removed in ("/ata", "/deposit"):
        try:
            urllib.request.urlopen(urllib.request.Request(f"http://127.0.0.1:{RELAYER_PORT}{removed}", data=b"x", method="POST"))
            raise AssertionError(f"{removed} should have returned 400/404")
        except urllib.error.HTTPError as e:
            assert e.code in (400, 404)

    server_cfg = GATE_DIR / "server.json"
    server_cfg.write_text(json.dumps({
        "port": DEMO_PORT,
        "web": str(SRC_DIR / "demo-solflare-browser/web"),
        "run": str(run_dir),
        "rpc_url_file": str(rpc_file),
        "receipts": str(receipts_dir),
        "relayer": f"127.0.0.1:{RELAYER_PORT}",
        "public_hosts": ["127.0.0.1"],
        "setup_binary": setup_bin,
        "cluster": "localnet",
        "limits": {
            "relay_read": [2000, 5000],
            "submit": [100, 200],
            "checkpoint": [100, 200],
            "rpc": [5000, 10000],
            "send": [200, 500],
            "receipt": [500, 1000],
        },
    }, indent=2))
    srv_log = open(GATE_DIR / "demo-server.log", "w")
    PROCS.append(subprocess.Popen(
        [sys.executable, str(SRC_DIR / "demo-solflare-browser/devnet/demo_server.py"), str(server_cfg)],
        stdout=srv_log, stderr=subprocess.STDOUT,
    ))
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"{DEMO_URL}/demo/config.json", timeout=2) as r:
                cfg_json = json.load(r)
                break
        except Exception:
            time.sleep(0.2)
    else:
        raise RuntimeError("demo_server did not start")
    assert cfg_json["display"] == {"symbol": "SOL", "per": 1000, "unit": 1000000, "decimals": 3}
    print("STEP 5 OK: relayer and demo_server running; /fees and /config.json verified", flush=True)

    # 6. Launch headless Chromium
    chrome = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
    cdp_port = 23100 + os.getpid() % 500
    prof_dir = GATE_DIR / "chromium-profile"
    chrome_log = open(GATE_DIR / "chrome.log", "w")
    PROCS.append(subprocess.Popen([
        str(chrome), "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-background-networking",
        "--disable-software-rasterizer", "--disable-dev-shm-usage",
        f"--user-data-dir={prof_dir}", f"--remote-debugging-port={cdp_port}", "about:blank",
    ], stdout=chrome_log, stderr=subprocess.STDOUT))
    for _ in range(100):
        try:
            tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json"))
            tab1_info = next(t for t in tabs if t["type"] == "page")
            break
        except Exception:
            time.sleep(0.2)
    else:
        raise RuntimeError("chrome did not open CDP")

    tab1 = CdpTab(tab1_info["webSocketDebuggerUrl"])
    page_url = f"{DEMO_URL}/demo/?provider=test&key={test_provider_key}&run=solgate"
    tab1.call("Page.navigate", {"url": page_url})
    tab1.wait_for("document.querySelector('#connect') !== null", 30, "connect button")

    # No USDC / quick prover text
    body_text = tab1.eval("document.body.innerText")
    assert "USDC" not in body_text and "quick prover" not in body_text.lower(), "found forbidden USDC or quick prover text"

    # Connect wallet
    tab1.eval("document.querySelector('#connect').click()")
    tab1.wait_for("window.syncResult && !window.syncResult.error && document.querySelector('#open-shield') && !document.querySelector('#v-home').hidden", 90, "connect + initial sync")
    print("STEP 6 OK: connected wallet in headless Chromium", flush=True)

    def shield_sol(tab, amount_str):
        tab.eval("document.querySelector('#open-shield').click()")
        tab.eval(f"{{const el=document.querySelector('#deposit-amount'); el.value='{amount_str}'; el.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 15, "shield button enabled")
        tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
        res = tab.wait_for("window.demoResult", 120, f"shield {amount_str}")
        assert not res.get("error"), f"shield failed: {res}"
        assert res.get("provider_signatures") == 1, f"expected 1 wallet sig, got {res.get('provider_signatures')}"
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 30, "shield receipt")
        rtext = tab.eval("document.querySelector('#receipt-text').textContent")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after shield")
        return res, rtext

    # Test 1: Shield 1 SOL
    res_s1, rtext_s1 = shield_sol(tab1, "1")
    assert "1.000 SOL" in rtext_s1, f"unexpected shield receipt: {rtext_s1}"
    bal_after_s1 = tab1.eval("document.querySelector('#balance-total').textContent")
    assert "1.000" in bal_after_s1, f"unexpected balance after shield: {bal_after_s1}"
    v_bal = rpc("getBalance", [vault_pk, {"commitment": "finalized"}])["value"]
    assert v_bal == rent_min_0 + (8 + 1000) * 1_000_000, f"vault mismatch after shield: {v_bal}"
    print(f"TEST 1 OK: shielded 1.000 SOL (1 sig, vault={v_bal} lamports)", flush=True)

    # Test 2: Refusals
    tab1.eval("document.querySelector('#open-send').click()")
    # 2a: sub-0.001 SOL step
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0.0005'; el.dispatchEvent(new Event('input'));}")
    hint_step = tab1.eval("document.querySelector('#pay-hint').textContent")
    dis_step = tab1.eval("document.querySelector('#prove').disabled")
    assert "0.001 SOL" in hint_step and dis_step, f"step refusal failed: hint={hint_step}, dis={dis_step}"
    # 2b: zero amount
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0'; el.dispatchEvent(new Event('input'));}")
    hint_zero = tab1.eval("document.querySelector('#pay-hint').textContent")
    dis_zero = tab1.eval("document.querySelector('#prove').disabled")
    assert "Minimum" in hint_zero and dis_zero, f"zero refusal failed: hint={hint_zero}"
    # 2c: native vault address on public send
    tab1.eval("document.querySelector('#seg-public').click()")
    tab1.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0.1'; el.dispatchEvent(new Event('input'));}")
    tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{vault_pk}'; pa.dispatchEvent(new Event('input'));}}")
    hint_vault = tab1.eval("document.querySelector('#pay-hint').textContent")
    tab1.eval("document.querySelector('#withdraw').click()")
    st_vault = tab1.eval("document.querySelector('#status').textContent")
    assert "vault" in hint_vault.lower() and "vault" in st_vault.lower(), f"vault refusal failed: {hint_vault} / {st_vault}"
    # 2d: relayer payout address on public send
    payout_str = str(keys["payout"].pubkey())
    tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{payout_str}'; pa.dispatchEvent(new Event('input'));}}")
    tab1.eval("document.querySelector('#withdraw').click()")
    st_payout = tab1.eval("document.querySelector('#status').textContent")
    assert "relayer" in st_payout.lower(), f"payout refusal failed: {st_payout}"
    # 2e: non-plain-SOL program account (pool master) on public send -> worker refuses
    master_str = demo["pool_account"]
    tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{master_str}'; pa.dispatchEvent(new Event('input'));}}")
    tab1.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
    res_prog = tab1.wait_for("window.demoResult", 60, "program account refusal")
    assert res_prog.get("error") and "plain SOL account" in res_prog["error"], f"program dest not refused: {res_prog}"
    tab1.wait_for("!window.__dbg().busy && !document.querySelector('#v-send').hidden", 15, "back to send after refusal")
    # Check fee display before send
    fee_text = tab1.eval("document.querySelector('#pay-fee').textContent")
    assert "0.002 SOL" in fee_text, f"fee not shown: {fee_text}"
    print("TEST 2 OK: all refusals passed (0.0005 step, 0, vault dest, payout dest, program account dest) & fee 0.002 SOL shown", flush=True)

    # Record balances before relayed payments for exact cost measurement!
    funding_before = rpc("getBalance", [str(keys["funding"].pubkey()), {"commitment": "finalized"}])["value"]
    payer_before = rpc("getBalance", [str(keys["payer"].pubkey()), {"commitment": "finalized"}])["value"]
    payout_before = rpc("getBalance", [str(keys["payout"].pubkey()), {"commitment": "finalized"}])["value"]
    payments_count = 0

    # Test 3: Private send 0.2 SOL to Wallet 2
    tab1.eval("document.querySelector('#seg-private').click()")
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0.2'; el.dispatchEvent(new Event('input'));}")
    tab1.wait_for("!document.querySelector('#prove').disabled", 10, "prove enabled")
    tab1.eval("window.demoResult=null; document.querySelector('#prove').click()")
    res_p1 = tab1.wait_for("window.demoResult", 300, "private send 0.2")
    assert not res_p1.get("error"), f"private send failed: {res_p1}"
    payments_count += 1
    tab1.wait_for("!document.querySelector('#v-receipt').hidden", 30, "private receipt")
    tab1.eval("document.querySelector('#receipt-done').click()")
    tab1.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after private send")
    print(f"TEST 3 OK: private send 0.200 SOL settled ({res_p1['step_seconds']:.1f}s)", flush=True)

    # Test 4: Wallet 2 scans and sees 0.200 SOL
    tab1.eval("{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:1'; sc.dispatchEvent(new Event('change'));}")
    res_scan = tab1.wait_for("window.demoResult", 90, "wallet 2 scan")
    assert not res_scan.get("error") and res_scan.get("value") == 200, f"wallet 2 scan failed: {res_scan}"
    rec_text = tab1.eval("document.querySelector('#received').textContent")
    assert "0.200 SOL" in rec_text, f"unexpected received banner: {rec_text}"
    print(f"TEST 4 OK: Wallet 2 scanned and saw 0.200 SOL ({rec_text})", flush=True)

    # Switch back to Main
    tab1.eval("{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:0'; sc.dispatchEvent(new Event('change'));}")
    tab1.wait_for("window.demoResult", 90, "switch back to Main")

    # Test 5: Public send 0.1 SOL to fresh 0-lamport address
    fresh1 = str(keys["fresh1"].pubkey())
    assert rpc("getBalance", [fresh1, {"commitment": "finalized"}])["value"] == 0
    tab1.eval("document.querySelector('#open-send').click()")
    tab1.eval("document.querySelector('#seg-public').click()")
    tab1.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{fresh1}'; pa.dispatchEvent(new Event('input'));}}")
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0.1'; el.dispatchEvent(new Event('input'));}")
    tab1.wait_for("!document.querySelector('#withdraw').disabled", 10, "withdraw enabled")
    tab1.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
    res_w1 = tab1.wait_for("window.demoResult", 300, "public send 0.1")
    assert not res_w1.get("error"), f"public send failed: {res_w1}"
    payments_count += 1
    fresh1_after = rpc("getBalance", [fresh1, {"commitment": "finalized"}])["value"]
    assert fresh1_after == 100_000_000, f"fresh1 expected 100_000_000 lamports, got {fresh1_after}"
    tab1.wait_for("!document.querySelector('#v-receipt').hidden", 30, "public receipt")
    tab1.eval("document.querySelector('#receipt-done').click()")
    tab1.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after public send")
    print(f"TEST 5 OK: public send 0.100 SOL to fresh address settled ({res_w1['step_seconds']:.1f}s, bal={fresh1_after})", flush=True)

    # Test 6: Two concurrent payments at the same time (submit two separate proofs concurrently to relayer)
    # Use a second Chromium profile (separate OPFS lock) with a second wallet (payer) OR prove two notes and submit simultaneously.
    # Even better: open a second headless Chromium instance with its own profile using a separate funded test user?
    # Or use the same user's Wallet 2 (0.200 SOL note) in a second Chromium instance while Tab 1 spends Main's 0.696 SOL note!
    # Wait: demo_server's test-provider returns user.key, so BOTH profiles derive the SAME accounts[0] and accounts[1]!
    # Profile 1 spends Main (accounts[0] = 0.696 SOL note) -> Wallet 3 (0.05 SOL),
    # Profile 2 switches to Wallet 2 (accounts[1] = 0.200 SOL note) and sends publicly -> fresh2 (0.05 SOL)!
    # Wait: in page.js, step('withdrawal') uses identity = accounts[0] (Main), UNLESS we send from two different runs/notes:
    # Let's shield a second note in Profile 2? No, Profile 1 and Profile 2 share the same user.key!
    # Wait: if Profile 1 spends its largest note (0.696 SOL), and Profile 2 has a DIFFERENT wallet? No, even simpler:
    # In Profile 1, we can prove Payment A (Main -> Wallet 3, 0.05 SOL) and Payment B (after Main gets change? No, same note can't be spent twice!).
    # How did demo-relayer-20261201 test concurrent payments? With TWO notes in the same wallet OR two different wallets!
    # Look: Main has 0.696 SOL (1 note). If Main shields 0.300 SOL, Main has TWO notes: 0.696 and 0.300!
    # Wait: `pick()` picks the largest note! So in Profile 2, if we want two simultaneous payments through the page,
    # let's check: in Profile 1, Main has 0.696 SOL. In Profile 2, we can open a second Chrome with a DIFFERENT test key?
    # Or in Profile 2, we select `acct:1` (Wallet 2, which holds 0.200 SOL) and scan it, then in `withdrawal` (or `payment`),
    # wait: `page.js` line 203 uses `accounts[name==='scan'?pickIdx($('#scan-select').value):0]`, so `payment`/`withdrawal` always uses `accounts[0]`.
    # So the cleanest way to run two concurrent payments through the relayer with two different notes is:
    # Use `tab1` (Main, 0.696 SOL -> private send 0.05 SOL to Wallet 3) AND simultaneously a second Chrome profile with a second funded user (or second BrowserPayment)!
    # Let's check: we can run a second Chrome profile on `tab2` that connects to the SAME page, and we can simply shield 0.5 SOL into a second note? No, `pick()` picks largest.
    # Instead, let's check how `devnet/c_pair.sh` or `demo_server.py` did concurrent payments!
    # Even simpler: in `tab2`, we can temporarily pass `&user=...`? No, `demo_server.py` reads `user.key`.
    # What if we temporarily swap `user.key` to `fresh2.key` (airdropped 2 SOL) after Profile 1 is already signed in?!
    # YES!! Profile 1 is ALREADY signed in (its `sig` and `accounts` are in memory in Tab 1)!
    # If we airdrop 2 SOL to `user2` (`fresh2`), write `fresh2.key` to `user.key` (after saving `user.key`), start Chrome #2, connect (it gets `fresh2`'s wallet!), shield 0.5 SOL, and then trigger Payment 3 (Chrome #1: Main -> Wallet 3, 0.05 SOL) and Payment 4 (Chrome #2: User2 -> fresh3, 0.05 SOL) AT THE EXACT SAME TIME!
    # That tests TWO REAL CONCURRENT USERS driving the page simultaneously through the relayer!
    sig_u2 = rpc("requestAirdrop", [str(keys["fresh2"].pubkey()), 5 * 10**9])
    wait_finalized(sig_u2)
    orig_user_key = (priv_dir / "user.key").read_bytes()
    write_secret(priv_dir / "user.key", (priv_dir / "fresh2.key").read_bytes())

    cdp_port2 = cdp_port + 1
    prof_dir2 = GATE_DIR / "chromium-profile-2"
    chrome_log2 = open(GATE_DIR / "chrome2.log", "w")
    PROCS.append(subprocess.Popen([
        str(chrome), "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-background-networking",
        "--disable-software-rasterizer", "--disable-dev-shm-usage",
        f"--user-data-dir={prof_dir2}", f"--remote-debugging-port={cdp_port2}", "about:blank",
    ], stdout=chrome_log2, stderr=subprocess.STDOUT))
    for _ in range(100):
        try:
            tabs2 = json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp_port2}/json"))
            tab2_info = next(t for t in tabs2 if t["type"] == "page")
            break
        except Exception:
            time.sleep(0.2)
    tab2 = CdpTab(tab2_info["webSocketDebuggerUrl"])
    tab2.call("Page.navigate", {"url": f"{DEMO_URL}/demo/?provider=test&key={test_provider_key}&run=solgate2"})
    tab2.wait_for("document.querySelector('#connect') !== null", 30, "tab2 connect")
    tab2.eval("document.querySelector('#connect').click()")
    tab2.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 90, "tab2 sync")
    # Restore user.key immediately after tab2 connected
    write_secret(priv_dir / "user.key", orig_user_key)
    # Tab 2 shields 0.5 SOL
    shield_sol(tab2, "0.5")

    # Now trigger TWO payments at the SAME time:
    # Tab 1: private send 0.05 SOL to Wallet 3
    # Tab 2: public send 0.05 SOL to fresh3
    fresh3 = str(keys["fresh3"].pubkey())
    tab1.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-private').click();")
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
    tab1.wait_for("!document.querySelector('#prove').disabled", 10, "tab1 prove enabled")

    tab2.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-public').click();")
    tab2.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab2.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{fresh3}'; pa.dispatchEvent(new Event('input'));}}")
    tab2.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
    tab2.wait_for("!document.querySelector('#withdraw').disabled", 10, "tab2 withdraw enabled")

    # Click both simultaneously! (1/8 chance both nullifiers map to the same output lane, in which case one cleanly gets 'Try again'.)
    tab1.eval("window.demoResult=null; document.querySelector('#prove').click()")
    tab2.eval("window.demoResult=null; document.querySelector('#withdraw').click()")

    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        f1 = ex.submit(tab1.wait_for, "window.demoResult", 300, "concurrent tab1")
        f2 = ex.submit(tab2.wait_for, "window.demoResult", 300, "concurrent tab2")
        res_c1, res_c2 = f1.result(), f2.result()
    if res_c1.get("error") and "Try again" in res_c1["error"] and not res_c2.get("error"):
        print("NOTE: concurrent tab1 hit same output lane as tab2 (1/8 collision); retrying tab1", flush=True)
        tab1.wait_for("!window.__dbg().busy && !document.querySelector('#v-send').hidden", 20, "tab1 back to send")
        tab1.eval("window.demoResult=null; document.querySelector('#prove').click()")
        res_c1 = tab1.wait_for("window.demoResult", 300, "concurrent tab1 retry")
    elif res_c2.get("error") and "Try again" in res_c2["error"] and not res_c1.get("error"):
        print("NOTE: concurrent tab2 hit same output lane as tab1 (1/8 collision); retrying tab2", flush=True)
        tab2.wait_for("!window.__dbg().busy && !document.querySelector('#v-send').hidden", 20, "tab2 back to send")
        tab2.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
        res_c2 = tab2.wait_for("window.demoResult", 300, "concurrent tab2 retry")
    assert not res_c1.get("error"), f"concurrent payment 1 failed: {res_c1}"
    assert not res_c2.get("error"), f"concurrent payment 2 failed: {res_c2}"
    payments_count += 2
    assert rpc("getBalance", [fresh3, {"commitment": "finalized"}])["value"] == 50_000_000
    for tb in (tab1, tab2):
        tb.wait_for("!document.querySelector('#v-receipt').hidden", 30, "concurrent receipt")
        tb.eval("document.querySelector('#receipt-done').click()")
        tb.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after concurrent")
    print(f"TEST 6 OK: two concurrent payments settled ({res_c1['step_seconds']:.1f}s, {res_c2['step_seconds']:.1f}s)", flush=True)

    # Test 7: Restart relayer, then run 2 more payments (total = 6 relayed payments)
    relayer_proc.terminate()
    relayer_proc.wait(timeout=10)
    relayer_proc2, fees_json2 = start_relayer("2")
    assert fees_json2 == fees_json
    print("STEP 7a OK: relayer restarted cleanly", flush=True)

    # Payment 5: Tab 1 public send 0.05 SOL to fresh1
    tab1.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-public').click();")
    tab1.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{fresh1}'; pa.dispatchEvent(new Event('input'));}}")
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
    tab1.wait_for("!document.querySelector('#withdraw').disabled", 10, "p5 withdraw")
    tab1.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
    res_p5 = tab1.wait_for("window.demoResult", 300, "payment 5 after restart")
    assert not res_p5.get("error"), f"payment 5 failed: {res_p5}"
    payments_count += 1
    tab1.wait_for("!document.querySelector('#v-receipt').hidden", 30, "p5 receipt")
    tab1.eval("document.querySelector('#receipt-done').click()")
    tab1.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after p5")

    # Payment 6: Tab 2 private send 0.05 SOL to Wallet 2
    tab2.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-private').click();")
    tab2.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
    tab2.wait_for("!document.querySelector('#prove').disabled", 10, "p6 prove")
    tab2.eval("window.demoResult=null; document.querySelector('#prove').click()")
    res_p6 = tab2.wait_for("window.demoResult", 300, "payment 6 after restart")
    assert not res_p6.get("error"), f"payment 6 failed: {res_p6}"
    payments_count += 1
    tab2.wait_for("!document.querySelector('#v-receipt').hidden", 30, "p6 receipt")
    print(f"TEST 7 OK: post-restart payments 5 & 6 settled ({res_p5['step_seconds']:.1f}s, {res_p6['step_seconds']:.1f}s)", flush=True)

    # Wait briefly for any background checkpoint to finalize before measuring final balances
    time.sleep(3)

    # 8. On-chain audits
    # 8a: User pubkeys appear in ZERO relayer transactions
    user_pks = {str(keys["user"].pubkey()), str(keys["fresh2"].pubkey())}
    funding_sigs = rpc("getSignaturesForAddress", [str(keys["funding"].pubkey()), {"commitment": "finalized", "limit": 1000}])
    relayer_tx_count = 0
    for row in funding_sigs:
        sig = row["signature"]
        tx = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        if not tx:
            continue
        # Skip the initial airdrop transaction (no instructions to pool/upload/system from funding)
        msg = tx["transaction"]["message"]
        akeys = list(msg["accountKeys"])
        for grp in ("writable", "readonly"):
            akeys.extend(tx["meta"].get("loadedAddresses", {}).get(grp, []))
        if akeys[0] != str(keys["funding"].pubkey()):
            continue  # airdrop
        relayer_tx_count += 1
        overlap = user_pks.intersection(akeys)
        assert not overlap, f"USER ACCOUNT LEAKED in relayer tx {sig}: {overlap}"
    print(f"AUDIT 1 OK: checked {relayer_tx_count} relayer transactions; user accounts appeared in 0", flush=True)

    # 8b: Vault lamports == rent_min(0) + sum(unspent notes) * 10^6
    # Provisioning: 8 units
    # Shield 1 (Tab 1): +1000 units
    # Shield 2 (Tab 2): +500 units
    # Withdrawals: 100 (p2) + 50 (p4) + 50 (p5) = -200 units
    # Fees: 6 payments * 2 units = -12 units
    expected_outstanding_units = 8 + 1000 + 500 - 200 - 12
    expected_vault_lamports = rent_min_0 + expected_outstanding_units * 1_000_000
    actual_vault_lamports = rpc("getBalance", [vault_pk, {"commitment": "finalized"}])["value"]
    assert actual_vault_lamports == expected_vault_lamports, (
        f"vault invariant failed: actual={actual_vault_lamports}, expected={expected_vault_lamports} "
        f"(rent_min={rent_min_0}, units={expected_outstanding_units})"
    )
    print(f"AUDIT 2 OK: vault lamports {actual_vault_lamports} == rent_min({rent_min_0}) + {expected_outstanding_units} * 10^6", flush=True)

    # 8c: Relayer real cost per payment over the 6 payments
    funding_after = rpc("getBalance", [str(keys["funding"].pubkey()), {"commitment": "finalized"}])["value"]
    payer_after = rpc("getBalance", [str(keys["payer"].pubkey()), {"commitment": "finalized"}])["value"]
    payout_after = rpc("getBalance", [str(keys["payout"].pubkey()), {"commitment": "finalized"}])["value"]

    funding_spent = funding_before - funding_after
    checkpoint_spent = payer_before - payer_after
    payout_earned = payout_after - payout_before
    marker_rent = rpc("getMinimumBalanceForRentExemption", [208])
    cp_rent = rpc("getMinimumBalanceForRentExemption", [144])
    page_rent = rpc("getMinimumBalanceForRentExemption", [8256])
    amortized_page_rent = page_rent / 256.0
    per_payment_funding = funding_spent / payments_count
    per_payment_cp = checkpoint_spent / payments_count
    per_payment_total = per_payment_funding + per_payment_cp + amortized_page_rent
    fee_per_payment = payout_earned / payments_count

    summary = {
        "status": "PASS",
        "payments": payments_count,
        "relayer_txs_audited": relayer_tx_count,
        "user_leak_count": 0,
        "vault_lamports": actual_vault_lamports,
        "rent_min_0": rent_min_0,
        "outstanding_units": expected_outstanding_units,
        "funding_spent_total": funding_spent,
        "checkpoint_spent_total": checkpoint_spent,
        "payout_earned_total": payout_earned,
        "per_payment_funding_lamports": round(per_payment_funding, 2),
        "per_payment_checkpoint_lamports": round(per_payment_cp, 2),
        "marker_rent_lamports": marker_rent,
        "checkpoint_rent_lamports": cp_rent,
        "page_rent_lamports": page_rent,
        "amortized_page_rent_lamports": round(amortized_page_rent, 2),
        "total_real_cost_per_payment_lamports": round(per_payment_total, 2),
        "fee_per_payment_lamports": round(fee_per_payment, 2),
        "net_margin_per_payment_lamports": round(fee_per_payment - per_payment_total, 2),
    }
    (GATE_DIR / "gate-summary.json").write_text(json.dumps(summary, indent=2))
    print("GATE SUMMARY:", json.dumps(summary, indent=2), flush=True)
    tab1.close()
    tab2.close()

if __name__ == "__main__":
    main()
