#!/usr/bin/env python3
"""End-to-end local gate for the Aspis V2 browser wallet (SOL and SPL pools).

Runs against a local LiteSVM 0.16.0 JSON-RPC server (Agave 4.2.1 runtime,
sigverify=true, strict 1,299,999 CU cap) with the V2-PIN-6 Pool ELF
(74863c57...) and Verifier ELF (e164995b...), driving headless Chromium over CDP.
No network deployments, no real wallets; throwaway keys only.

Usage:
  v2_wallet_e2e.py <gate_dir> <v2_elf_dir> <aux_elf_dir> <noop_so> <bin_dir> <web_dir> <server_py> <out_json>
"""
import atexit, base64, hashlib, json, os, pathlib, shutil, struct, subprocess, sys, time, urllib.error, urllib.request
import websocket
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import MessageV0
from solders.pubkey import Pubkey
from solders.transaction import VersionedTransaction

PIN_POOL_SHA256 = "74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486"
PIN_VERIFIER_SHA256 = "e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed"
PIN_REGISTRY_SHA256 = "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328"
PIN_UPLOAD_SHA256 = "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f"

# Program IDs matching the V2-PIN-5 verifier ELF (72256713: POOL=[0x41;32], REGISTRY=[0x44;32])
POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
LOADER_V3 = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
BPF_LOADER_2 = "BPFLoader2111111111111111111111111111111111"

RPC_PORT = int(os.environ.get("V2_RPC_PORT", "28899"))
FAUCET_PORT = int(os.environ.get("V2_FAUCET_PORT", "29900"))
GOSSIP_PORT = int(os.environ.get("V2_GOSSIP_PORT", "28001"))
RELAYER_PORT = int(os.environ.get("V2_RELAYER_PORT", "28791"))
DEMO_PORT = int(os.environ.get("V2_DEMO_PORT", "28790"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"
DEMO_URL = f"http://127.0.0.1:{DEMO_PORT}"

GATE_DIR = pathlib.Path(sys.argv[1]).resolve()
V2_ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
AUX_ELF_DIR = pathlib.Path(sys.argv[3]).resolve()
NOOP_SO = pathlib.Path(sys.argv[4]).resolve()
BIN_DIR = pathlib.Path(sys.argv[5]).resolve()
WEB_DIR = pathlib.Path(sys.argv[6]).resolve()
SERVER_PY = pathlib.Path(sys.argv[7]).resolve()
OUT_JSON = pathlib.Path(sys.argv[8]).resolve()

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

def stop_proc(p):
    if p in PROCS:
        PROCS.remove(p)
    try:
        p.terminate()
        p.wait(timeout=8)
    except Exception:
        try: p.kill()
        except Exception: pass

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

B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58dec(s):
    n = 0
    for ch in s:
        n = n * 58 + B58_ALPHABET.index(ch)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\x00" * (len(s) - len(s.lstrip("1"))) + body

def pool_settlements():
    # (settlement slot, expiry_slot) of every ASQ2 settlement on the Pool, oldest first
    out = []
    rows = rpc("getSignaturesForAddress", [POOL_ID, {"commitment": "finalized", "limit": 1000}])
    for row in reversed(rows):
        tx = rpc("getTransaction", [row["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        if not tx or tx["meta"]["err"] is not None:
            continue
        akeys = list(tx["transaction"]["message"]["accountKeys"])
        for ix in tx["transaction"]["message"]["instructions"]:
            if akeys[ix["programIdIndex"]] == POOL_ID and len(ix["data"]) > 400:
                raw = b58dec(ix["data"])
                if raw[:4] == b"ASQ2":
                    out.append((tx["slot"], struct.unpack("<I", raw[113 + 312:113 + 316])[0]))
    return out

def wait_finalized(sig):
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            assert st["err"] is None, f"tx {sig} failed: {st['err']}"
            return
        time.sleep(0.25)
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
                print("PAGE EXCEPTION:", json.dumps(v["params"]["exceptionDetails"])[:400], flush=True)
            if v.get("id") == sid:
                if "error" in v:
                    raise RuntimeError(f"CDP {method} error: {v['error']}")
                return v["result"]
    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")
    def wait_for(self, expr, timeout=240, label="condition"):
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

def launch_chrome(chrome_bin, prof_dir, cdp_port, log_path):
    log = open(log_path, "w")
    proc = subprocess.Popen([
        str(chrome_bin), "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-background-networking",
        "--disable-software-rasterizer", "--disable-dev-shm-usage",
        f"--user-data-dir={prof_dir}", f"--remote-debugging-port={cdp_port}", "about:blank",
    ], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(proc)
    for _ in range(100):
        try:
            tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json"))
            tab_info = next(t for t in tabs if t["type"] == "page")
            return proc, CdpTab(tab_info["webSocketDebuggerUrl"])
        except Exception:
            time.sleep(0.2)
    raise RuntimeError("chrome did not open CDP")

def main():
    if GATE_DIR.exists():
        raise FileExistsError(GATE_DIR)
    GATE_DIR.mkdir(parents=True)
    acct_dir = GATE_DIR / "accounts"
    acct_dir.mkdir()

    # 1. Verify pinned V2-PIN-2 ELFs & aux ELFs
    pool_raw = (V2_ELF_DIR / "aspis_pool.so").read_bytes()
    ver_raw = (V2_ELF_DIR / "aspis_r1_cost_probe_program.so").read_bytes()
    reg_raw = (AUX_ELF_DIR / "aspis_registry.so").read_bytes()
    up_raw = (AUX_ELF_DIR / "aspis_upload.so").read_bytes()
    pool_hash = hashlib.sha256(pool_raw).hexdigest()
    ver_hash = hashlib.sha256(ver_raw).hexdigest()
    reg_hash = hashlib.sha256(reg_raw).hexdigest()
    up_hash = hashlib.sha256(up_raw).hexdigest()
    assert pool_hash == PIN_POOL_SHA256, f"pool ELF hash mismatch: {pool_hash}"
    assert ver_hash == PIN_VERIFIER_SHA256, f"verifier ELF hash mismatch: {ver_hash}"
    assert reg_hash == PIN_REGISTRY_SHA256, f"registry ELF hash mismatch: {reg_hash}"
    assert up_hash == PIN_UPLOAD_SHA256, f"upload ELF hash mismatch: {up_hash}"
    for pid, raw in [(POOL_ID, pool_raw), (VERIFIER_ID, ver_raw), (REGISTRY_ID, reg_raw), (UPLOAD_ID, up_raw)]:
        write_loader_v3_accounts(acct_dir, pid, raw)
    write_bpf2_account(acct_dir, NOOP_ID, NOOP_SO.read_bytes())
    print("STEP 1 OK: verified V2-PIN-5 ELFs (48502802 / 72256713 / c0327271 / aea11f3e)", flush=True)

    # 2. Generate throwaway keys
    priv_dir = GATE_DIR / "keys"
    priv_dir.mkdir(mode=0o700, parents=True)
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user", "fresh1", "fresh2"):
        seed = os.urandom(32)
        write_secret(priv_dir / f"{name}.key", seed)
        keys[name] = Keypair.from_seed(seed)
    test_key = base64.urlsafe_b64encode(os.urandom(18)).decode().rstrip("=")
    write_secret(priv_dir / "test-provider.enabled", test_key.encode())
    rpc_file = GATE_DIR / "rpc-url"
    rpc_file.write_text(RPC_URL + "\n")

    # 3. Start local LiteSVM 0.16.0 JSON-RPC server (Agave 4.2.1: sBPF v3 + SIMD-0385 tx v1 + sigverify + 1,299,999 CU)
    rpc_bin = os.environ.get("LITESVM_RPC_BIN", str(BIN_DIR / "v2-litesvm-rpc"))
    val_cmd = [
        rpc_bin,
        "--listen", f"127.0.0.1:{RPC_PORT}",
        "--cu-limit", "1299999",
        "--heap-size", "262144",
        "--program", f"{POOL_ID}:{V2_ELF_DIR / 'aspis_pool.so'}",
        "--program", f"{VERIFIER_ID}:{V2_ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{REGISTRY_ID}:{AUX_ELF_DIR / 'aspis_registry.so'}",
        "--program", f"{UPLOAD_ID}:{AUX_ELF_DIR / 'aspis_upload.so'}",
        "--program", f"{NOOP_ID}:{NOOP_SO}",
    ]
    val_log = open(GATE_DIR / "validator.log", "w")
    PROCS.append(subprocess.Popen(val_cmd, stdout=val_log, stderr=subprocess.STDOUT))
    for _ in range(120):
        try:
            if rpc("getHealth") == "ok": break
        except Exception:
            time.sleep(0.2)
    else:
        raise RuntimeError("litesvm_rpc_v2 did not start")
    genesis = rpc("getGenesisHash")
    for name, sol in [("payer", 50), ("funding", 50), ("user", 50)]:
        wait_finalized(rpc("requestAirdrop", [str(keys[name].pubkey()), sol * 10**9]))
    rent_min_0 = rpc("getMinimumBalanceForRentExemption", [0])
    print(f"STEP 2 OK: validator healthy, genesis={genesis}, rent_min(0)={rent_min_0}", flush=True)

    setup_bin = str(BIN_DIR / "setup_v2")
    relayer_bin = str(BIN_DIR / "relayer_v2")
    cosigner_bin = str(BIN_DIR / "cosigner_v2")
    chrome_bin = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
    cdp_base = 24100 + os.getpid() % 400

    report = {
        "pool_elf_sha256": pool_hash,
        "verifier_elf_sha256": ver_hash,
        "registry_elf_sha256": reg_hash,
        "upload_elf_sha256": up_hash,
        "guards": {},
        "sol": {"setup_cu": {}, "operations": []},
        "spl": {"setup_cu": {}, "operations": []},
        "audits": {},
    }

    def start_stack(tag, run_dir, demo, fee_val, payout_acct, port_offset=0):
        rport = RELAYER_PORT + port_offset
        dport = DEMO_PORT + port_offset
        is_spl = demo.get("token_program") == "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
        rcfg = GATE_DIR / f"relayer-{tag}.json"
        rcfg.write_text(json.dumps({
            "listen": f"127.0.0.1:{rport}",
            "rpc_url": RPC_URL, "allow_loopback_http": True,
            "funding_key_path": str(priv_dir / "funding.key"),
            "pool": POOL_ID,
            "mint": demo["mint"],
            "unit": demo["unit"],
            "registry_program": REGISTRY_ID,
            "verifier": VERIFIER_ID,
            "upload_program": UPLOAD_ID,
            "payout_account": payout_acct,
            "fee_table": [[demo["asset_id"], fee_val, fee_val]],
        }, indent=2))
        rlog = open(GATE_DIR / f"relayer-{tag}.log", "w")
        rproc = subprocess.Popen([relayer_bin, str(rcfg)], stdout=rlog, stderr=subprocess.STDOUT)
        PROCS.append(rproc)
        for _ in range(40):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{rport}/fees", timeout=2) as r:
                    fees = json.load(r)
                    assert fees["fee_table"] == [[demo["asset_id"], fee_val, fee_val]]
                    assert "deposit_sponsor" not in fees, "relayer_v2 must not expose deposit_sponsor"
                    break
            except Exception:
                time.sleep(0.2)
        else:
            raise RuntimeError(f"relayer {tag} failed to start")

        cosigner_addr = None
        if is_spl:
            cport = rport + 20
            ccfg = GATE_DIR / f"cosigner-{tag}.json"
            ccfg.write_text(json.dumps({
                "listen": f"127.0.0.1:{cport}",
                "rpc_url": RPC_URL, "allow_loopback_http": True,
                "deposit_sponsor_key_path": str(priv_dir / "payer.key"),
                "pool": POOL_ID,
                "mint": demo["mint"],
                "asset_id": demo["asset_id"],
                "unit": demo["unit"],
            }, indent=2))
            clog = open(GATE_DIR / f"cosigner-{tag}.log", "w")
            cproc = subprocess.Popen([cosigner_bin, str(ccfg)], stdout=clog, stderr=subprocess.STDOUT)
            PROCS.append(cproc)
            for _ in range(40):
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{cport}/fees", timeout=2) as r:
                        cfees = json.load(r)
                        assert "deposit_sponsor" in cfees
                        break
                except Exception:
                    time.sleep(0.2)
            else:
                raise RuntimeError(f"cosigner_v2 {tag} failed to start")
            cosigner_addr = f"127.0.0.1:{cport}"

        scfg = GATE_DIR / f"server-{tag}.json"
        receipts_dir = GATE_DIR / f"receipts-{tag}"
        receipts_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        scfg_obj = {
            "port": dport,
            "web": str(WEB_DIR),
            "run": str(run_dir),
            "rpc_url_file": str(rpc_file),
            "receipts": str(receipts_dir),
            "retain_receipts": True,
            "relayer": f"127.0.0.1:{rport}",
            "public_hosts": ["127.0.0.1"],
            "setup_binary": setup_bin,
            "cluster": "localnet",
            "limits": {
                "relay_read": [5000, 10000], "submit": [200, 400], "checkpoint": [200, 400],
                "rpc": [10000, 20000], "send": [400, 800], "receipt": [1000, 2000],
            },
        }
        if cosigner_addr:
            scfg_obj["cosigner"] = cosigner_addr
        keeper_bin = BIN_DIR / "keeper_v2"
        if keeper_bin.exists():
            scfg_obj["keeper_binary"] = str(keeper_bin)
        scfg.write_text(json.dumps(scfg_obj, indent=2))
        slog = open(GATE_DIR / f"server-{tag}.log", "w")
        sproc = subprocess.Popen([sys.executable, str(SERVER_PY), str(scfg)], stdout=slog, stderr=subprocess.STDOUT,
                                 env={**os.environ, "V2_DEMO_RPC_TRACE": str(GATE_DIR / f"rpc-trace-{tag}.log")})
        PROCS.append(sproc)
        for _ in range(40):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{dport}/demo/config.json", timeout=2) as r:
                    json.load(r)
                    break
            except Exception:
                time.sleep(0.2)
        else:
            raise RuntimeError(f"demo_server_v2 {tag} failed to start")
        return rproc, sproc, f"http://127.0.0.1:{dport}"

    KEYMODE = os.environ.get("V2_KEYMODE", "signature")
    COIN = os.environ.get("V2_COIN", "largest")  # the scripted note arithmetic assumes largest-first; "random" is the shipped default
    KEY_PW = "orbit-velvet-anchor-pepper-bridge-cloud"
    wallets_made = {}
    def connect_tab(tab, base_url, run_tag):
        # Key mode under test (R10): signature (pre-R10 accounts), random (recovery phrase,
        # restored from the phrase on a fresh device), password (Solflare + password), watch is
        # exercised in the CLI/LiteSVM test.
        extra = f"&keymode=signature"
        if KEYMODE == "random":
            if run_tag == "freshdevice":
                extra = f"&keymode=restore&kphrase={'+'.join(wallets_made['sol'].split())}"
            elif id(tab) in wallets_made:
                # a restarted demo stack has a new origin, so the saved wallet is not visible: restore
                extra = f"&keymode=restore&kphrase={'+'.join(wallets_made[id(tab)].split())}"
            else:
                extra = "&keymode=random"
        elif KEYMODE == "password":
            extra = f"&keymode=password&kpass={KEY_PW}"
        tab.call("Page.navigate", {"url": f"{base_url}/demo/?provider=test&key={test_key}&run={run_tag}&threads=8&coin={COIN}{extra}"})
        tab.wait_for("document.querySelector('#connect') !== null", 30, "connect button")
        tab.eval("document.querySelector('#connect').click()")
        try:
            tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 120, "connect + initial sync")
        except RuntimeError:
            sr = tab.eval("({syncResult: window.syncResult, status: document.querySelector('#status')?.textContent, homeHidden: document.querySelector('#v-home')?.hidden})")
            raise RuntimeError(f"connect_tab({run_tag}) failed: {sr}; page exceptions: {json.dumps(tab.exceptions)[:1500]}")
        if KEYMODE == "random" and "keymode=random" in extra:
            ph = tab.eval("window.v2TestPhrase")
            assert ph and len(ph.split()) == 24, "recovery phrase not available"
            wallets_made[id(tab)] = ph
            wallets_made.setdefault("sol", ph)
        elif KEYMODE == "random":
            wallets_made.setdefault(id(tab), wallets_made["sol"])
        assert tab.eval("window.v2KeyMode") == ({"signature": "signature", "random": "phrase", "password": "password"}[KEYMODE])

    def do_shield(tab, amt_str):
        tab.eval("document.querySelector('#open-shield').click()")
        tab.eval(f"{{const el=document.querySelector('#deposit-amount'); el.value='{amt_str}'; el.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 15, f"shield {amt_str} enabled")
        tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
        res = tab.wait_for("window.demoResult", 120, f"shield {amt_str}")
        assert not res.get("error"), f"shield failed: {res}"
        assert res.get("provider_signatures") == 1
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 30, "shield receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after shield")
        return res

    def do_private_send(tab, amt_str, recipient_value=None, pq_addr=None):
        tab.eval("document.querySelector('#open-send').click()")
        tab.eval("document.querySelector('#seg-private').click()")
        if pq_addr is not None:
            tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='address'; rs.dispatchEvent(new Event('change'));}")
            tab.eval(f"{{const pa=document.querySelector('#pq-address'); pa.value={json.dumps(pq_addr)}; pa.dispatchEvent(new Event('input'));}}")
            tab.wait_for("!document.querySelector('#pq-fingerprint').hidden", 15, "pq fingerprint")
        elif recipient_value is not None:
            tab.eval(f"{{const rs=document.querySelector('#recipient-select'); rs.value='{recipient_value}'; rs.dispatchEvent(new Event('change'));}}")
        tab.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amt_str}'; el.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#prove').disabled", 15, f"prove {amt_str} enabled")
        tab.eval("window.demoResult=null; document.querySelector('#prove').click()")
        res = tab.wait_for("window.demoResult", 300, f"private send {amt_str}")
        assert not res.get("error"), f"private send failed: {res}"
        assert res['prover_threads']==8 and res['prover_mode']=='sab-mt'
        assert res['proof_bytes']==65372 and res['verify_cu']<=1299999
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 30, "private receipt")
        assert tab.eval("document.querySelectorAll('#receipt-sigs a, #receipt-sigs span').length") >= 1, "D9: #receipt-sigs must be rendered"
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after private send")
        return res

    WD_DESTS = []
    def do_withdraw(tab, amt_str, dest_addr):
        WD_DESTS.append(dest_addr)
        tab.eval("document.querySelector('#open-send').click()")
        tab.eval("document.querySelector('#seg-public').click()")
        tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
        tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{dest_addr}'; pa.dispatchEvent(new Event('input'));}}")
        tab.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amt_str}'; el.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#withdraw').disabled", 15, f"withdraw {amt_str} enabled")
        tab.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
        res = tab.wait_for("window.demoResult", 300, f"withdraw {amt_str}")
        assert not res.get("error"), f"withdraw failed: {res}"
        assert res['prover_threads']==8 and res['prover_mode']=='sab-mt'
        assert res['proof_bytes']==65372 and res['verify_cu']<=1299999
        assert res.get('rpc_call_methods', []).count('account_facts') >= 1, f"destination read did not go through the relayer: {res.get('rpc_call_methods')}"
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 30, "withdraw receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after withdraw")
        return res

    # ==================== PART A: SOL POOL ====================
    sol_run = GATE_DIR / "run-sol"
    (sol_run / "private").mkdir(mode=0o700, parents=True)
    for k in priv_dir.iterdir():
        shutil.copy2(k, sol_run / "private" / k.name)
    subprocess.run([
        setup_bin, "setup", "--rpc", RPC_URL, "--key-dir", str(sol_run / "private"),
        "--record-dir", str(sol_run / "public"),
        "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--registry-hash", reg_hash, "--verifier-hash", ver_hash,
        "--expected-genesis", genesis, "--activation-delay", "12",
    ], check=True)
    sol_demo = json.loads((sol_run / "public/demo.json").read_text())
    report["sol"]["setup_cu"] = sol_demo["setup_cu"]
    print(f"STEP 3 OK: SOL pool setup complete: {sol_demo['setup_cu']}", flush=True)

    # Start SOL stack with fee 37
    r_sol37, s_sol37, url_sol37 = start_stack("sol37", sol_run, sol_demo, 37, str(keys["payout"].pubkey()), 0)
    c1_proc, tab1 = launch_chrome(chrome_bin, GATE_DIR / "prof-sol", cdp_base, GATE_DIR / "chrome-sol.log")

    # Run OPFS nonce store & guard worker test inside Chromium
    tab1.call("Page.navigate", {"url": f"{url_sol37}/demo/"})
    tab1.wait_for("document.readyState === 'complete'", 30, "page ready")
    guards_res = tab1.eval("""
      new Promise((resolve, reject) => {
        const w = new Worker('./guards-worker.js', {type: 'module'});
        w.onmessage = e => { w.terminate(); resolve(e.data); };
        w.onerror = e => { w.terminate(); reject(e.message); };
        w.postMessage({op: 'run'});
      })
    """)
    assert guards_res.get("reserve_before_use") and guards_res.get("reopen_rejects_duplicate") \
        and guards_res.get("changed_message_rejected") and guards_res.get("invalid_signature_rejected") \
        and guards_res.get("flush_failure_closed") and guards_res.get("ledger") == "OPFS-flushed", \
        f"guards failed: {guards_res}"
    report["guards"] = guards_res
    print(f"STEP 4 OK: OPFS nonce store & signature guards passed: {guards_res}", flush=True)

    # Connect wallet (SOL fee 37)
    connect_tab(tab1, url_sol37, "sol1")
    v2_accts = tab1.eval("window.v2Accounts")
    w2_addr = v2_accts[1]["address"]
    w3_owner = v2_accts[2]["owner"]
    assert w2_addr.startswith("aspis1") and len(w2_addr) == 2024

    # Shield 1.000 SOL twice
    r_sh1 = do_shield(tab1, "1")
    r_sh2 = do_shield(tab1, "1")
    report["sol"]["operations"].append({"op": "shield_sol_1", "cu": r_sh1["compute_units"], "step_seconds": round(r_sh1["step_seconds"], 3)})
    report["sol"]["operations"].append({"op": "shield_sol_2", "cu": r_sh2["compute_units"], "step_seconds": round(r_sh2["step_seconds"], 3)})
    bal = tab1.eval("document.querySelector('#balance-total').textContent")
    assert "2.000" in bal, f"expected 2.000 SOL, got {bal}"
    print(f"SOL TEST 1 OK: shielded 1.000 SOL twice (CU={r_sh1['compute_units']}, {r_sh2['compute_units']})", flush=True)

    if os.environ.get("V2_SCENARIO") == "expiry":
        # Client R12: the expiry of a browser payment comes from a slot read when the payment is built, also when
        # the last balance scan is far behind. The step that proves runs without a scan of its own, so a value
        # taken from the last scan (finalized state, older than the confirmed slot) can already be expired.
        assert KEYMODE == "signature"
        fresh_a = str(keys["fresh1"].pubkey())
        slot0 = rpc("getSlot")
        do_private_send(tab1, "0.4", pq_addr=w2_addr)
        s1 = pool_settlements()
        assert len(s1) == 1, s1
        settle1, exp1 = s1[-1]
        assert exp1 >= slot0 + 900 and 0 <= exp1 - settle1 <= 900, (slot0, settle1, exp1)
        # The wallet sits idle while the chain moves 1,000 slots, beyond the old 150-slot window and about the size of the 900-slot one.
        warped = rpc("aspisWarpSlot", [1000])
        assert warped >= slot0 + 1000
        do_withdraw(tab1, "0.2", fresh_a)
        s2 = pool_settlements()
        assert len(s2) == 2, s2
        settle2, exp2 = s2[-1]
        assert settle2 >= warped and exp2 >= warped + 900 and 0 <= exp2 - settle2 <= 900, (warped, settle2, exp2)
        assert exp2 > exp1 + 800, "the second payment's expiry did not follow the clock"
        assert rpc("getBalance", [fresh_a, {"commitment": "finalized"}])["value"] == 200_000_000
        report["audits"]["expiry_scenario"] = {
            "scan_to_payment_slots_idle": 1000,
            "payment_1": {"settlement_slot": settle1, "expiry_slot": exp1},
            "payment_2_after_idle": {"settlement_slot": settle2, "expiry_slot": exp2},
            "both_settled": True,
        }
        report["status"] = "PASS"
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
        print(f"EXPIRY SCENARIO PASSED: payment 1 settled at slot {settle1} with expiry {exp1}; after a 1,000-slot idle period payment 2 settled at slot {settle2} with expiry {exp2}", flush=True)
        return

    if os.environ.get("V2_SCENARIO") == "split":
        # Client R13: payments that no single note covers are sent as several ordinary payments after one approval.
        assert KEYMODE == "signature"
        def open_private(amt_str, pq_addr):
            tab1.eval("document.querySelector('#open-send').click()")
            tab1.eval("document.querySelector('#seg-private').click()")
            tab1.eval("{const rs=document.querySelector('#recipient-select'); rs.value='address'; rs.dispatchEvent(new Event('change'));}")
            tab1.eval(f"{{const pa=document.querySelector('#pq-address'); pa.value={json.dumps(pq_addr)}; pa.dispatchEvent(new Event('input'));}}")
            tab1.wait_for("!document.querySelector('#pq-fingerprint').hidden", 15, "pq fingerprint")
            tab1.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amt_str}'; el.dispatchEvent(new Event('input'));}}")
            tab1.wait_for("!document.querySelector('#prove').disabled", 15, f"prove {amt_str} enabled")
        def plan_texts():
            return tab1.eval("({title:document.querySelector('#split-title').textContent, parts:[...document.querySelectorAll('#split-parts li')].map(l=>l.textContent), total:document.querySelector('#split-total').textContent, privacy:document.querySelector('#split-privacy').textContent})")
        def finish_receipt():
            tab1.wait_for("!document.querySelector('#v-receipt').hidden", 60, "split receipt")
            tab1.eval("document.querySelector('#receipt-done').click()")
            tab1.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 60, "home after split")
        n0 = len(pool_settlements())
        # 1. 1.500 SOL from two 1.000 notes at fee 37: two payments, one approval, no payment sent before it.
        open_private("1.5", w2_addr)
        assert "Sent as 2 payments" in tab1.eval("document.querySelector('#pay-hint').textContent")
        tab1.eval("window.demoResult=null; document.querySelector('#prove').click()")
        tab1.wait_for("!document.querySelector('#v-split').hidden", 120, "plan approval view")
        pt = plan_texts()
        assert len(pt["parts"]) == 2 and "0.074" in pt["total"], pt
        assert len(pool_settlements()) == n0, "a payment was sent before the approval"
        tab1.eval("document.querySelector('#split-cancel').click()")
        tab1.wait_for("!document.querySelector('#v-send').hidden", 30, "cancelled plan returns to the send view")
        assert len(pool_settlements()) == n0 and tab1.eval("window.splitState().journal") is None
        tab1.eval("window.demoResult=null; document.querySelector('#prove').click()")
        tab1.wait_for("!document.querySelector('#v-split').hidden", 120, "plan approval view again")
        tab1.eval("document.querySelector('#split-confirm').click()")
        rep = tab1.wait_for("window.splitReport", 900, "split payment")
        assert rep["settled"] == [1, 2] and rep["remaining_amount"] == 0 and not rep["error"], rep
        finish_receipt()
        assert len(pool_settlements()) == n0 + 2
        assert all(r["proof_bytes"] == 65372 and r["verify_cu"] <= 1299999 for r in rep["results"]) and len(rep["results"]) == 2, rep
        cu_parts = [r["verify_cu"] for r in rep["results"]]
        # 2. A part that fails stops the plan, reports what settled, and a reload resumes it without resending part 1.
        do_shield(tab1, "0.5"); do_shield(tab1, "0.5")
        n1 = len(pool_settlements())
        fail_url = f"{url_sol37}/demo/?provider=test&key={test_key}&run=sol1&threads=8&coin={COIN}&keymode=signature&split_fail_part=2"
        tab1.call("Page.navigate", {"url": fail_url})
        tab1.wait_for("document.querySelector('#connect') !== null", 30, "connect button")
        tab1.eval("document.querySelector('#connect').click()")
        tab1.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 120, "reconnect")
        bal_notes = tab1.eval("window.hiddenBalance.notes.filter(n => n.status === 'unspent').map(n => n.value).sort((a,b)=>b-a)")
        total = sum(bal_notes)
        want = max(bal_notes) + 1  # more than any single note, within the balance
        open_private(f"{(want - 37) / 1000:.3f}", w2_addr)
        tab1.eval("window.demoResult=null; document.querySelector('#prove').click()")
        tab1.wait_for("!document.querySelector('#v-split').hidden", 120, "plan approval view (failure run)")
        tab1.eval("document.querySelector('#split-confirm').click()")
        rep = tab1.wait_for("window.splitReport", 900, "split payment with injected failure")
        assert rep["settled"] == [1] and rep["stopped_at"] == 2 and rep["remaining_amount"] > 0 and "injected" in rep["error"], rep
        assert len(pool_settlements()) == n1 + 1
        finish_receipt()
        tab1.wait_for("!document.querySelector('#split-banner').hidden", 60, "resume banner")
        # Reload without the injection: the journal in the encrypted store survives and the banner offers a resume.
        connect_tab(tab1, url_sol37, "sol1")
        tab1.wait_for("!document.querySelector('#split-banner').hidden", 60, "resume banner after reload")
        assert len(pool_settlements()) == n1 + 1, "reload must not resend anything"
        tab1.eval("window.splitReport=null; document.querySelector('#split-resume').click()")
        tab1.wait_for("!document.querySelector('#v-split').hidden", 60, "resume approval view")
        pt = plan_texts(); assert len(pt["parts"]) == 1, pt
        tab1.eval("document.querySelector('#split-confirm').click()")
        rep = tab1.wait_for("window.splitReport", 900, "resumed split")
        assert rep["settled"] == [1, 2] and rep["remaining_amount"] == 0, rep
        finish_receipt()
        assert len(pool_settlements()) == n1 + 2, "part 1 was resent or part 2 missing"
        assert tab1.eval("document.querySelector('#split-banner').hidden")
        cu_parts += [r["verify_cu"] for r in rep["results"]]
        # 3. A split withdrawal.
        notes = tab1.eval("window.hiddenBalance.notes.filter(n => n.status === 'unspent').map(n => n.value).sort((a,b)=>b-a)")
        wd_amount = max(notes) - 37 + 1  # more than one note can pay
        assert wd_amount + 37 <= sum(notes) - 37 * 1
        fresh_s = str(keys["fresh1"].pubkey())
        before = rpc("getBalance", [fresh_s, {"commitment": "finalized"}])["value"]
        tab1.eval("document.querySelector('#open-send').click()")
        tab1.eval("document.querySelector('#seg-public').click()")
        tab1.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
        tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{fresh_s}'; pa.dispatchEvent(new Event('input'));}}")
        tab1.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{wd_amount / 1000:.3f}'; el.dispatchEvent(new Event('input'));}}")
        tab1.wait_for("!document.querySelector('#withdraw').disabled", 15, "split withdraw enabled")
        tab1.eval("window.demoResult=null; window.splitReport=null; document.querySelector('#withdraw').click()")
        tab1.wait_for("!document.querySelector('#v-split').hidden", 120, "withdrawal plan view")
        tab1.eval("document.querySelector('#split-confirm').click()")
        rep = tab1.wait_for("window.splitReport", 900, "split withdrawal")
        assert rep["remaining_amount"] == 0 and not rep["error"], rep
        finish_receipt()
        after = rpc("getBalance", [fresh_s, {"commitment": "finalized"}])["value"]
        assert after - before == wd_amount * 1_000_000, (before, after, wd_amount)
        assert all(r["proof_bytes"] == 65372 and r["verify_cu"] <= 1299999 for r in rep["results"])
        cu_parts += [r["verify_cu"] for r in rep["results"]]
        report["audits"]["split_scenario"] = {"payment_parts": 2, "failure_resume": True, "withdrawal_parts": len(rep["settled"]), "verify_cu_per_part": cu_parts}
        gaps = [e - sl for sl, e in pool_settlements()]
        assert max(gaps) <= 900
        report["status"] = "PASS"
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
        print("SPLIT SCENARIO PASSED: approval shown before sending, cancel sends nothing, 2-part payment, injected failure stops at part 2, reload resumes without resending, split withdrawal", flush=True)
        return

    if os.environ.get("V2_SCENARIO") == "migrate":
        # Signature-only wallet sweeps everything to a new recovery-phrase wallet by private payments
        # (uniform random coin selection, no scripted arithmetic), then a fresh device restores the phrase.
        assert KEYMODE == "signature" and COIN == "random"
        assert tab1.eval("window.v2KeyMode") == "signature"
        assert not tab1.eval("document.querySelector('#migrate').hidden")
        tab1.eval("window.demoResult=null; document.querySelector('#migrate').click()")
        tab1.wait_for("window.v2Migration && document.querySelector('#status').textContent.startsWith('Funds moved')", 400, "migration")
        n_pay = tab1.eval("window.v2Migration.payments")
        new_phrase = tab1.eval("document.querySelector('#keys-out').value")
        assert n_pay == 2 and len(new_phrase.split()) == 24, (n_pay, len(new_phrase.split()))
        tab1.wait_for("document.querySelector('#balance-total').textContent.includes('0.000') ? true : null", 60, "old wallet emptied")
        c_new, tab_new = launch_chrome(chrome_bin, GATE_DIR / "prof-new", cdp_base + 3, GATE_DIR / "chrome-new.log")
        tab_new.call("Page.navigate", {"url": f"{url_sol37}/demo/?provider=test&key={test_key}&run=newwallet&threads=8&coin=random&keymode=restore&kphrase={'+'.join(new_phrase.split())}"})
        tab_new.wait_for("document.querySelector('#connect') !== null", 30, "new connect")
        tab_new.eval("document.querySelector('#connect').click()")
        tab_new.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 120, "new wallet sync")
        tab_new.wait_for("document.querySelector('#balance-total').textContent.includes('1.926') ? true : null", 30, "new wallet balance")
        report["audits"]["migrate_signature_to_phrase"] = {"payments": n_pay, "new_balance": "1.926 SOL", "old_balance": "0.000 SOL"}
        report["status"] = "PASS"
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
        print("MIGRATE SCENARIO PASSED: 2 private payments moved 1.926 SOL to a new phrase wallet; fresh device restored it", flush=True)
        return

    # Browser refusal checks (bad step, vault dest, payout dest, invalid PQ address)
    tab1.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-private').click();")
    tab1.eval("{const rs=document.querySelector('#recipient-select'); rs.value='address'; rs.dispatchEvent(new Event('change'));}")
    tab1.eval("{const pa=document.querySelector('#pq-address'); pa.value='aspis1truncated'; pa.dispatchEvent(new Event('input'));}")
    tab1.wait_for("document.querySelector('#pq-msg').textContent.length > 0", 10, "pq error")
    assert "Incomplete" in tab1.eval("document.querySelector('#pq-msg').textContent")
    tab1.eval("document.querySelector('#seg-public').click();")
    tab1.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab1.eval("{const el=document.querySelector('#pay-amount'); el.value='0.1'; el.dispatchEvent(new Event('input'));}")
    tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{sol_demo['vault']}'; pa.dispatchEvent(new Event('input'));}}")
    tab1.eval("document.querySelector('#withdraw').click()")
    assert "vault" in tab1.eval("document.querySelector('#status').textContent").lower()
    tab1.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{keys['payout'].pubkey()}'; pa.dispatchEvent(new Event('input'));}}")
    tab1.eval("document.querySelector('#withdraw').click()")
    assert "relayer" in tab1.eval("document.querySelector('#status').textContent").lower()
    tab1.eval("document.querySelector('#v-send [data-back]').click()")
    print("SOL TEST 2 OK: browser refusals (truncated PQ address, vault dest, payout dest) passed", flush=True)

    # Private transfer SOL (fee 37) using V2 PQ address (aspis1... version 3) to Wallet 2
    r_tr37 = do_private_send(tab1, "0.4", pq_addr=w2_addr)
    assert r_tr37["proof_bytes"] == 65372 and r_tr37["verify_cu"] <= 1_299_999
    report["sol"]["operations"].append({
        "op": "transfer_sol_fee37", "fee": 37,
        "proof_seconds": round(r_tr37["proof_seconds"], 3),
        "step_seconds": round(r_tr37["step_seconds"], 3),
        "verify_cu": r_tr37["verify_cu"], "proof_bytes": r_tr37["proof_bytes"],
    })
    print(f"SOL TEST 3 OK: private transfer SOL fee=37 (prove={r_tr37['proof_seconds']:.2f}s, e2e={r_tr37['step_seconds']:.2f}s, CU={r_tr37['verify_cu']})", flush=True)

    # Wallet 2 scans and sees 0.400 SOL
    tab1.eval("{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:1'; sc.dispatchEvent(new Event('change'));}")
    r_w2 = tab1.wait_for("window.demoResult", 90, "wallet 2 scan")
    assert not r_w2.get("error") and r_w2.get("value") == 400, f"wallet 2 scan: {r_w2}"
    assert "0.400 SOL" in tab1.eval("document.querySelector('#received').textContent")
    tab1.eval("{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:0'; sc.dispatchEvent(new Event('change'));}")
    tab1.wait_for("window.demoResult", 90, "back to main")
    print("SOL TEST 4 OK: Wallet 2 scanned X-Wing note and saw 0.400 SOL", flush=True)

    # Withdraw SOL (fee 37) to fresh 0-lamport address
    fresh1 = str(keys["fresh1"].pubkey())
    r_wd37 = do_withdraw(tab1, "0.2", fresh1)
    assert r_wd37["verify_cu"] <= 1_299_999
    assert rpc("getBalance", [fresh1, {"commitment": "finalized"}])["value"] == 200_000_000
    report["sol"]["operations"].append({
        "op": "withdraw_sol_fee37", "fee": 37,
        "proof_seconds": round(r_wd37["proof_seconds"], 3),
        "step_seconds": round(r_wd37["step_seconds"], 3),
        "verify_cu": r_wd37["verify_cu"], "proof_bytes": r_wd37["proof_bytes"],
    })
    print(f"SOL TEST 5 OK: withdraw SOL fee=37 (prove={r_wd37['proof_seconds']:.2f}s, e2e={r_wd37['step_seconds']:.2f}s, CU={r_wd37['verify_cu']})", flush=True)

    # Switch SOL relayer to fee 0 for: two equal withdrawals + fee-0 transfer
    stop_proc(r_sol37); stop_proc(s_sol37)
    r_sol0, s_sol0, url_sol0 = start_stack("sol0", sol_run, sol_demo, 0, str(keys["payout"].pubkey()), 2)
    connect_tab(tab1, url_sol0, "sol0")

    # Shield two equal 0.900 SOL notes (larger than existing 0.563 and 0.763 notes!)
    r_eq_sh1 = do_shield(tab1, "0.9")
    r_eq_sh2 = do_shield(tab1, "0.9")
    # Two equal withdrawals of 0.100 SOL (fee 0) -> each leaves an 0.800 SOL change note
    fresh2 = str(keys["fresh2"].pubkey())
    r_eq_wd1 = do_withdraw(tab1, "0.1", fresh2)
    r_eq_wd2 = do_withdraw(tab1, "0.1", fresh2)
    # Defect D3: change_salt MUST NOT appear in window.demoResult; verify distinctness via public change_commitment!
    assert "change_salt" not in r_eq_wd1 and "change_salt" not in r_eq_wd2, \
        "D3 violation: change_salt leaked to main thread demoResult"
    cm1 = r_eq_wd1["settlement"]["change_commitment"]
    cm2 = r_eq_wd2["settlement"]["change_commitment"]
    assert cm1 and cm2 and len(cm1) == 80 and cm1 != cm2, \
        f"two equal withdrawals MUST produce distinct change commitments: {cm1} vs {cm2}"
    assert rpc("getBalance", [fresh2, {"commitment": "finalized"}])["value"] == 200_000_000
    warn_after_eq = tab1.eval("document.querySelector('#dupnf-warning').textContent")
    assert warn_after_eq == "", f"unexpected duplicate warning after two equal withdrawals: {warn_after_eq}"
    bal_notes_eq = tab1.eval("window.hiddenBalance.notes.filter(n => n.status === 'unspent').map(n => n.value).sort((a,b)=>b-a)")
    assert bal_notes_eq.count(800) == 2, f"expected TWO unspent 800-unit change notes, got {bal_notes_eq}"
    report["sol"]["operations"].append({
        "op": "withdraw_sol_equal_1_fee0", "fee": 0,
        "proof_seconds": round(r_eq_wd1["proof_seconds"], 3),
        "step_seconds": round(r_eq_wd1["step_seconds"], 3),
        "verify_cu": r_eq_wd1["verify_cu"], "distinct_change_salts": True,
    })
    report["sol"]["operations"].append({
        "op": "withdraw_sol_equal_2_fee0", "fee": 0,
        "proof_seconds": round(r_eq_wd2["proof_seconds"], 3),
        "step_seconds": round(r_eq_wd2["step_seconds"], 3),
        "verify_cu": r_eq_wd2["verify_cu"], "distinct_change_salts": True,
    })
    print(f"SOL TEST 6 OK: two equal withdrawals (fee=0) produced distinct change salts and 2 spendable 0.800 SOL changes (CU={r_eq_wd1['verify_cu']}, {r_eq_wd2['verify_cu']})", flush=True)

    # Spend one of those 0.800 SOL change notes via fee-0 private transfer!
    r_tr0 = do_private_send(tab1, "0.15", recipient_value="acct:1")
    assert r_tr0["verify_cu"] <= 1_299_999
    report["sol"]["operations"].append({
        "op": "transfer_sol_fee0", "fee": 0,
        "proof_seconds": round(r_tr0["proof_seconds"], 3),
        "step_seconds": round(r_tr0["step_seconds"], 3),
        "verify_cu": r_tr0["verify_cu"],
    })
    print(f"SOL TEST 7 OK: fee-0 private transfer from change note settled (prove={r_tr0['proof_seconds']:.2f}s, CU={r_tr0['verify_cu']})", flush=True)

    # V2-PIN-5 Faerie Gold deposit checks on Wallet 3 (acct:2):
    # 1. Legacy AS2D v1 (96-byte header, version=1) MUST be rejected by Pool 48502802.
    # 2. AS2D v2 with stale expected_leaf_index MUST be rejected with StaleDepositLeafIndex (0x4153_203A).
    # 3. Two AS2D v2 deposits to Wallet 3 in lane 0 (150 and 600) MUST receive distinct Pool-derived
    #    salts and distinct commitments, yielding unspent balance 0.750 SOL with 0 warnings.
    lane0_pk = sol_demo["lanes"][0]
    lane0_raw = base64.b64decode(rpc("getAccountInfo", [lane0_pk, {"encoding": "base64", "commitment": "finalized"}])["value"]["data"][0])
    lane0_seq = struct.unpack_from("<Q", lane0_raw, 80)[0]
    lane0_page = str(Pubkey.find_program_address([b"root-page", bytes(Pubkey.from_string(lane0_pk)), struct.pack("<Q", lane0_seq // 128)], Pubkey.from_string(POOL_ID))[0])
    payer_kp = keys["payer"]
    cu_ix = Instruction(Pubkey.from_string("ComputeBudget111111111111111111111111111111"), bytes([2]) + struct.pack("<I", 1_299_999), [])
    dep_accs = [
        AccountMeta(Pubkey.from_string(sol_demo["pool_account"]), False, False),
        AccountMeta(Pubkey.from_string(lane0_pk), False, True),
        AccountMeta(Pubkey.from_string(lane0_page), False, True),
        AccountMeta(payer_kp.pubkey(), True, True),
        AccountMeta(Pubkey.from_string(sol_demo["vault"]), False, True),
        AccountMeta(Pubkey.from_string("11111111111111111111111111111111"), False, False),
    ]
    v1_data = bytearray(96)
    v1_data[0:4] = b"AS2D"; v1_data[4] = 1; v1_data[6] = 24
    v1_data[8:48] = bytes.fromhex(w3_owner)
    v1_data[48:88] = bytes.fromhex("01000000" * 10)
    struct.pack_into("<I", v1_data, 88, 150)
    bh_v1 = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx_v1 = VersionedTransaction(MessageV0.try_compile(payer_kp.pubkey(), [cu_ix, Instruction(Pubkey.from_string(POOL_ID), bytes(v1_data), dep_accs)], [], bh_v1), [payer_kp])
    v1_rejected = False
    try:
        rpc("sendTransaction", [base64.b64encode(bytes(tx_v1)).decode(), {"encoding": "base64", "skipPreflight": False}])
    except RuntimeError as e:
        v1_rejected = True
    assert v1_rejected, "V2-PIN-5 Pool accepted legacy AS2D v1 deposit!"

    stale_res = subprocess.run([
        setup_bin, "inject-deposit", "--rpc", RPC_URL, "--key-dir", str(sol_run / "private"),
        "--pool", POOL_ID, "--asset-id", "1",
        "--owner-hex", w3_owner, "--lane", "0", "--expected-leaf-index", str(lane0_seq - 1), "--amount", "150",
    ], capture_output=True, text=True)
    assert stale_res.returncode != 0 and ("1095966778" in stale_res.stderr or "4153203a" in stale_res.stderr.lower() or "StaleDepositLeafIndex" in stale_res.stderr), \
        f"expected StaleDepositLeafIndex (0x4153_203A), got rc={stale_res.returncode} stderr={stale_res.stderr}"

    for amt in ("150", "600"):
        subprocess.run([
            setup_bin, "inject-deposit", "--rpc", RPC_URL, "--key-dir", str(sol_run / "private"),
            "--pool", POOL_ID, "--asset-id", "1",
            "--owner-hex", w3_owner, "--lane", "0", "--amount", amt,
        ], check=True)
    # Switch to Wallet 3 in headless Chrome and verify both deposits received distinct derived salts!
    tab1.eval("{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:2'; sc.dispatchEvent(new Event('change'));}")
    r_fg = tab1.wait_for("window.demoResult", 90, "wallet 3 Faerie Gold scan")
    assert not r_fg.get("error") and r_fg.get("value") == 600, f"expected max received note 600, got {r_fg}"
    fg_warn = tab1.eval("document.querySelector('#dupnf-warning').textContent")
    fg_hidden = tab1.eval("document.querySelector('#dupnf-warning').hidden")
    fg_totals = tab1.eval("window.hiddenBalance.totals")
    fg_notes = tab1.eval("window.hiddenBalance.notes")
    assert fg_hidden and fg_warn == "", f"unexpected duplicate warning on distinct Pool-derived salts: hidden={fg_hidden} text={fg_warn!r}"
    assert fg_totals == [{"asset": 1, "value": "750"}], f"expected total 750 from distinct derived salts, got {fg_totals}"
    w3_unspent_cms = [n["commitment"] for n in fg_notes if n["status"] == "unspent"]
    assert len(w3_unspent_cms) == 2 and len(set(w3_unspent_cms)) == 2
    tab1.wait_for("document.querySelector('#balance-total').textContent.includes('0.750') ? true : null", 10, "balance animation to 0.750 SOL")
    fg_bal = tab1.eval("document.querySelector('#balance-total').textContent")
    report["audits"]["faerie_gold_pin3_deposits"] = {
        "legacy_as2d_v1_rejected": True,
        "stale_expected_leaf_index_rejected_0x4153203a": True,
        "injected_amounts_lane0": [150, 600],
        "distinct_commitments": len(set(w3_unspent_cms)),
        "total_balance": fg_bal.strip(),
        "warnings_count": 0,
    }
    print(f"SOL TEST 8 OK: AS2D v1 rejected, stale leaf rejected (0x4153_203A), lane-0 derived salts distinct (balance={fg_bal.strip()})", flush=True)

    # Fresh device rescan: brand new empty Chrome profile (zero OPFS, zero localStorage)
    c_fresh, tab_fresh = launch_chrome(chrome_bin, GATE_DIR / "prof-fresh", cdp_base + 1, GATE_DIR / "chrome-fresh.log")
    t_rescan0 = time.monotonic()
    connect_tab(tab_fresh, url_sol0, "freshdevice")
    rescan_s = time.monotonic() - t_rescan0
    tab_fresh.wait_for("document.querySelector('#balance-total').textContent.includes('2.776') ? true : null", 10, "fresh balance animation to 2.776 SOL")
    fresh_main_bal = tab_fresh.eval("document.querySelector('#balance-total').textContent")
    fresh_main_notes = tab_fresh.eval("window.hiddenBalance.notes.filter(n=>n.status==='unspent').map(n=>n.value).sort((a,b)=>b-a)")
    # Expected Main unspent notes: 800 (second equal wd change), 763 (wd37 change), 650 (800 - 150 tr0 change), 563 (tr37 change) = 2,776 units = 2.776 SOL
    assert fresh_main_notes == [800, 763, 650, 563], f"fresh rescan notes mismatch: {fresh_main_notes}"
    assert "2.776" in fresh_main_bal, f"fresh rescan balance mismatch: {fresh_main_bal}"
    # Also verify fresh device recovers Wallet 3's two Pool-derived deposit notes!
    tab_fresh.eval("{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:2'; sc.dispatchEvent(new Event('change'));}")
    tab_fresh.wait_for("window.demoResult", 90, "fresh device wallet 3 scan")
    assert tab_fresh.eval("document.querySelector('#dupnf-warning').hidden")
    tab_fresh.wait_for("document.querySelector('#balance-total').textContent.includes('0.750') ? true : null", 10, "fresh w3 balance animation to 0.750 SOL")
    assert "0.750" in tab_fresh.eval("document.querySelector('#balance-total').textContent")
    report["audits"]["fresh_device_rescan"] = {
        "main_unspent_notes": fresh_main_notes,
        "main_balance": fresh_main_bal.strip(),
        "rescan_seconds": round(rescan_s, 3),
        "wallet3_balance": "0.750 SOL",
    }
    print(f"SOL TEST 9 OK: fresh device rescan recovered exact notes {fresh_main_notes} ({fresh_main_bal.strip()}) in {rescan_s:.2f}s", flush=True)

    if KEYMODE in ("random", "password"):
        # Watch-only (incoming viewing key) on a third profile: shows received notes, cannot build a spend.
        tab1.eval("document.querySelector('#export-ivk').click()")
        ivk = tab1.eval("document.querySelector('#keys-out').value")
        assert ivk.startswith("aspisivk1:"), "viewing key export"
        c_watch, tab_watch = launch_chrome(chrome_bin, GATE_DIR / "prof-watch", cdp_base + 3, GATE_DIR / "chrome-watch.log")
        tab_watch.call("Page.navigate", {"url": f"{url_sol0}/demo/?provider=test&key={test_key}&run=watch&threads=8&coin={COIN}&keymode=watch&kivk={ivk}"})
        tab_watch.wait_for("document.querySelector('#connect') !== null", 30, "watch connect button")
        tab_watch.eval("document.querySelector('#connect').click()")
        tab_watch.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 120, "watch connect + sync")
        assert tab_watch.eval("window.v2KeyMode") == "watch"
        watch_values = tab_watch.eval("window.hiddenBalance.notes.map(n=>n.value).sort((a,b)=>b-a)")
        for v in fresh_main_notes:
            assert v in watch_values, f"watch-only wallet missed note {v}: {watch_values}"
        tab_watch.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-private').click();")
        tab_watch.eval("{const el=document.querySelector('#pay-amount'); el.value='0.01'; el.dispatchEvent(new Event('input'));}")
        assert tab_watch.eval("document.querySelector('#open-send').hidden"), "watch-only home offers no send"
        tab_watch.eval("window.demoResult=null; {const b=document.querySelector('#prove'); b.disabled=false; b.click();}")
        wres = tab_watch.wait_for("window.demoResult", 60, "watch-only spend refusal")
        assert "watch-only" in (wres.get("error") or ""), f"watch-only spend must be refused: {wres}"
        # A watch-only host issues receiving addresses from the viewing key alone.
        assert not tab_watch.eval("document.querySelector('#issue-address').hidden")
        tab_watch.eval("document.querySelector('#issue-address').click()")
        tab_watch.eval("document.querySelector('#issue-address').click()")
        issued = tab_watch.eval("window.v2Issued")
        assert len(issued) == 2 and issued[0]["address"] != issued[1]["address"], issued
        main_addr = tab1.eval("window.v2Accounts[0].address")
        assert all(i["address"] != main_addr for i in issued)
        tab1.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-private').click();")
        tab1.eval("{const rs=document.querySelector('#recipient-select'); rs.value='address'; rs.dispatchEvent(new Event('change'));}")
        tab1.eval(f"{{const pa=document.querySelector('#pq-address'); pa.value={json.dumps(issued[0]['address'])}; pa.dispatchEvent(new Event('input'));}}")
        tab1.wait_for("!document.querySelector('#pq-fingerprint').hidden", 15, "sender accepts an issued address")
        tab1.eval("document.querySelector('[data-back]').click()")
        report["audits"]["watch_only"] = {"notes_seen": len(watch_values), "contains_all_unspent_main_notes": True, "spend_refused": True}
        print(f"SOL TEST 9b OK: watch-only viewing key shows {len(watch_values)} notes and refuses to spend", flush=True)
        stop_proc(c_watch)

        # Full viewing key: spends and the full balance, no payee names, cannot spend.
        tab1.eval("document.querySelector('#export-fvk').click()")
        fvk = tab1.eval("document.querySelector('#keys-out').value")
        assert fvk.startswith("aspisfvk1:"), "full viewing key export"
        c_fvk, tab_fvk = launch_chrome(chrome_bin, GATE_DIR / "prof-fvk", cdp_base + 4, GATE_DIR / "chrome-fvk.log")
        tab_fvk.call("Page.navigate", {"url": f"{url_sol0}/demo/?provider=test&key={test_key}&run=fvk&threads=8&coin={COIN}&keymode=watch&kivk={fvk}"})
        tab_fvk.wait_for("document.querySelector('#connect') !== null", 30, "fvk connect button")
        tab_fvk.eval("document.querySelector('#connect').click()")
        tab_fvk.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 120, "fvk connect + sync")
        fvk_totals = tab_fvk.eval("window.hiddenBalance.totals")
        assert fvk_totals == [{"asset": 1, "value": "2776"}], fvk_totals  # the spending wallet's balance (SOL TEST 9)
        fvk_hist = tab_fvk.eval("window.v2History")
        # History of the main account on the restored device (the selector was left on wallet 3).
        tab_fresh.eval("{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:0'; sc.dispatchEvent(new Event('change'));}")
        tab_fresh.wait_for("window.demoResult", 90, "fresh device main account scan")
        tab_fresh.wait_for("window.v2History && window.v2History.length ? true : null", 30, "fresh device history")
        main_hist = tab_fresh.eval("window.v2History")
        assert fvk_hist and all(h["payee_owner"] is None if "payee_owner" in h else True for h in fvk_hist)
        assert sorted((h["signature"], h["amount"]) for h in fvk_hist) == sorted((h["signature"], h["amount"]) for h in main_hist)
        report["audits"]["full_viewing_key"] = {"balance_equals_spending_wallet": True, "outgoing_payments_seen": len(fvk_hist), "payees_visible": False}
        print(f"SOL TEST 9c OK: full viewing key shows balance {fvk_totals} and {len(fvk_hist)} sent payments, no payee", flush=True)
        stop_proc(c_fvk)

        # Outgoing recovery on the restored device, payee naming, disclosure and its verification.
        fresh_hist = tab_fresh.eval("window.v2History")
        assert sorted((h["signature"], h["amount"]) for h in fresh_hist) == sorted((h["signature"], h["amount"]) for h in main_hist), "restored wallet recovers sent history"
        assert any(h.get("payee") is None for h in fresh_hist), "payees outside the candidate set stay unnamed"
        tab_fresh.eval(f"document.querySelector('#payee-address').value={json.dumps(w2_addr)}; document.querySelector('#payee-label').value='second account'; document.querySelector('#payee-add').click()")
        tab_fresh.wait_for("window.v2History && window.v2History.some(h=>h.payee==='second account') ? true : null", 120, "payee named")
        named = [h for h in tab_fresh.eval("window.v2History") if h.get("payee") == "second account"]
        assert named and all(h["kind"] == "transfer" for h in named)
        tab_fresh.eval("Array.from(document.querySelectorAll('#history-list li')).find(li=>li.textContent.includes('second account')).querySelector('button').click()")
        pkg = tab_fresh.eval("window.v2Disclosure")
        assert pkg, tab_fresh.eval("document.querySelector('#disclosure-msg').textContent + ' ' + (window.v2DisclosureErr||'')")
        assert "nullifier" not in pkg and '"key"' not in pkg
        tab_fresh.eval(f"document.querySelector('#verify-in').value={json.dumps(pkg)}; window.v2Verified=null; document.querySelector('#verify-run').click()")
        v = tab_fresh.wait_for("window.v2Verified", 60, "disclosure verification")
        assert v.get("verified") is True and v["value"] == named[0]["amount"], v
        bad = json.loads(pkg); bad["note"]["value"] += 1
        tab_fresh.eval(f"document.querySelector('#verify-in').value={json.dumps(json.dumps(bad))}; window.v2Verified=null; document.querySelector('#verify-run').click()")
        v2 = tab_fresh.wait_for("window.v2Verified", 60, "tampered disclosure")
        assert v2.get("error"), v2
        report["audits"]["outgoing_recovery_and_disclosure"] = {"restored_history_matches": True, "payee_named_by_candidate": True, "disclosure_value": v["value"], "tamper_rejected": True}
        print(f"SOL TEST 9d OK: restored device recovered {len(fresh_hist)} sent payments; disclosure of {v['value']} units verified, tampering rejected", flush=True)

    # Audit OPFS isolation (D6) on SOL profile before closing tab1
    opfs_audit = tab1.eval("""
      (async () => {
        const root = await navigator.storage.getDirectory();
        let hasV1 = false;
        try { await root.getDirectoryHandle('aspis-rpc-bridge'); hasV1 = true; } catch {}
        const dir = await root.getDirectoryHandle('aspis-v2-rpc-bridge');
        const text = await (await (await dir.getFileHandle('ledger.jsonl')).getFile()).text();
        let sessionRows = 0, plaintextKey = 0, plaintextSalt = 0, encRows = 0;
        for (const line of text.split('\\n').filter(Boolean)) {
          const row = JSON.parse(line);
          if (row.entry?.kind === 'session') sessionRows++;
          if (row.entry?.kind === 'enc-data') encRows++;
          if (row.entry?.kind === 'data') {
            const s = JSON.stringify(row.entry.value || '');
            if (s.includes('"key":')) plaintextKey++;
            if (s.includes('"salt":')) plaintextSalt++;
          }
        }
        return {hasV1, sessionRows, plaintextKey, plaintextSalt, encRows};
      })()
    """)
    assert not opfs_audit["hasV1"], f"D6: V1 OPFS dir must not be created: {opfs_audit}"
    assert opfs_audit["sessionRows"] == 0, f"D6: unused session keys written to OPFS: {opfs_audit}"
    assert opfs_audit["plaintextKey"] == 0 and opfs_audit["plaintextSalt"] == 0, f"D6: plaintext secrets in OPFS: {opfs_audit}"
    assert opfs_audit["encRows"] > 0, f"D6: expected encrypted OPFS cache entries: {opfs_audit}"
    report["audits"]["opfs_isolation"] = opfs_audit

    # Audit D6 RPC lane/marker privacy on private transfer (transfer_sol_fee37):
    assert "getMultipleAccounts" in r_tr37.get("rpc_call_methods", []), f"D6: expected 8-lane getMultipleAccounts in {r_tr37.get('rpc_call_methods')}"
    assert "getProgramAccounts" in r_tr37.get("rpc_call_methods", []), f"D6: expected bulk marker getProgramAccounts in {r_tr37.get('rpc_call_methods')}"
    assert r_tr37.get("rpc_call_methods", []).count("getAccountInfo") <= 1, f"D6: unexpected single-account reads (only checkpoint allowed): {r_tr37.get('rpc_call_methods')}"
    report["audits"]["private_transfer_rpc_methods"] = r_tr37.get("rpc_call_methods", [])

    tab1.close(); tab_fresh.close()
    stop_proc(c1_proc); stop_proc(c_fresh); stop_proc(r_sol0); stop_proc(s_sol0)

    # Audit SOL vault conservation:
    # 8 prov + 1000 + 1000 + 900 + 900 + 150 + 600 deposits = 4558 units
    # outflows: 200 (wd37) + 37 (tr37 fee) + 37 (wd37 fee) + 100 (eq1) + 100 (eq2) = 474 units
    expected_sol_units = 4558 - 474
    actual_sol_vault = rpc("getBalance", [sol_demo["vault"], {"commitment": "finalized"}])["value"]
    assert actual_sol_vault == rent_min_0 + expected_sol_units * 1_000_000, \
        f"SOL vault mismatch: {actual_sol_vault} vs {rent_min_0 + expected_sol_units * 1_000_000}"
    report["audits"]["sol_vault_lamports"] = actual_sol_vault
    report["audits"]["sol_outstanding_units"] = expected_sol_units

    # ==================== PART B: SPL POOL ====================
    spl_run = GATE_DIR / "run-spl"
    (spl_run / "private").mkdir(mode=0o700, parents=True)
    for k in priv_dir.iterdir():
        shutil.copy2(k, spl_run / "private" / k.name)
    subprocess.run([
        setup_bin, "setup", "--spl", "--rpc", RPC_URL, "--key-dir", str(spl_run / "private"),
        "--record-dir", str(spl_run / "public"),
        "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--registry-hash", reg_hash, "--verifier-hash", ver_hash,
        "--expected-genesis", genesis, "--activation-delay", "12",
    ], check=True)
    spl_demo = json.loads((spl_run / "public/demo.json").read_text())
    report["spl"]["setup_cu"] = spl_demo["setup_cu"]
    print(f"STEP 5 OK: SPL pool setup complete: {spl_demo['setup_cu']}", flush=True)

    # SPL fee 37: shield, private transfer, withdraw
    r_spl37, s_spl37, url_spl37 = start_stack("spl37", spl_run, spl_demo, 37, spl_demo["payout_token_account"], 4)
    c_spl, tab_spl = launch_chrome(chrome_bin, GATE_DIR / "prof-spl", cdp_base + 2, GATE_DIR / "chrome-spl.log")
    connect_tab(tab_spl, url_spl37, "spl37")

    r_spl_sh = do_shield(tab_spl, "1")
    report["spl"]["operations"].append({"op": "shield_spl", "cu": r_spl_sh["compute_units"], "step_seconds": round(r_spl_sh["step_seconds"], 3)})
    assert "1.000" in tab_spl.eval("document.querySelector('#balance-total').textContent")

    r_spl_tr37 = do_private_send(tab_spl, "0.3", recipient_value="acct:1")
    assert r_spl_tr37["verify_cu"] <= 1_299_999
    report["spl"]["operations"].append({
        "op": "transfer_spl_fee37", "fee": 37,
        "proof_seconds": round(r_spl_tr37["proof_seconds"], 3),
        "step_seconds": round(r_spl_tr37["step_seconds"], 3),
        "verify_cu": r_spl_tr37["verify_cu"],
    })

    r_spl_wd37 = do_withdraw(tab_spl, "0.2", spl_demo["dest1_token_account"])
    assert r_spl_wd37["verify_cu"] <= 1_299_999
    d1_amt = int(rpc("getTokenAccountBalance", [spl_demo["dest1_token_account"], {"commitment": "finalized"}])["value"]["amount"])
    assert d1_amt == 200 * 1_000, f"SPL dest1 mismatch: {d1_amt}"
    report["spl"]["operations"].append({
        "op": "withdraw_spl_fee37", "fee": 37,
        "proof_seconds": round(r_spl_wd37["proof_seconds"], 3),
        "step_seconds": round(r_spl_wd37["step_seconds"], 3),
        "verify_cu": r_spl_wd37["verify_cu"],
    })
    print(f"SPL TEST 1-3 OK: shield (CU={r_spl_sh['compute_units']}), transfer fee=37 (prove={r_spl_tr37['proof_seconds']:.2f}s, CU={r_spl_tr37['verify_cu']}), withdraw fee=37 (prove={r_spl_wd37['proof_seconds']:.2f}s, CU={r_spl_wd37['verify_cu']})", flush=True)

    # SPL fee 0: withdraw to dest2
    stop_proc(r_spl37); stop_proc(s_spl37)
    r_spl0, s_spl0, url_spl0 = start_stack("spl0", spl_run, spl_demo, 0, spl_demo["payout_token_account"], 6)
    connect_tab(tab_spl, url_spl0, "spl0")
    r_spl_wd0 = do_withdraw(tab_spl, "0.1", spl_demo["dest2_token_account"])
    assert r_spl_wd0["verify_cu"] <= 1_299_999
    d2_amt = int(rpc("getTokenAccountBalance", [spl_demo["dest2_token_account"], {"commitment": "finalized"}])["value"]["amount"])
    assert d2_amt == 100 * 1_000, f"SPL dest2 mismatch: {d2_amt}"
    report["spl"]["operations"].append({
        "op": "withdraw_spl_fee0", "fee": 0,
        "proof_seconds": round(r_spl_wd0["proof_seconds"], 3),
        "step_seconds": round(r_spl_wd0["step_seconds"], 3),
        "verify_cu": r_spl_wd0["verify_cu"],
    })
    print(f"SPL TEST 4 OK: withdraw fee=0 (prove={r_spl_wd0['proof_seconds']:.2f}s, CU={r_spl_wd0['verify_cu']})", flush=True)


    if os.environ.get("V2_SCENARIO") == "drain":
        # DEVNET6 reported that withdrawing the leftover SPL notes ("drain") failed with a page script error and then
        # "missing proof field". Here the SPL withdrawals run alone, one note at a time, then as a split withdrawal.
        def spl_notes_when(count):
            # the balance refresh after a step runs in the background; wait for it instead of reading a stale list
            return tab_spl.wait_for(f"window.hiddenBalance && window.hiddenBalance.notes.filter(n => n.status === 'unspent').length === {count} ? window.hiddenBalance.notes.filter(n => n.status === 'unspent').map(n => n.value).sort((a,b)=>b-a) : null", 60, f"{count} unspent SPL notes")
        left = spl_notes_when(1); assert left, left
        drained = []
        do_shield(tab_spl, "0.2")
        for v in spl_notes_when(2):
            res = do_withdraw(tab_spl, f"{v / 1000:.3f}", spl_demo["dest2_token_account"])
            assert res["verify_cu"] <= 1_299_999 and res["proof_bytes"] == 65372
            drained.append({"value": v, "verify_cu": res["verify_cu"]})
        assert tab_spl.wait_for("window.hiddenBalance && window.hiddenBalance.notes.filter(n => n.status === 'unspent').length === 0 ? true : null", 60, "all SPL notes drained")
        do_shield(tab_spl, "0.2"); do_shield(tab_spl, "0.2")
        tab_spl.eval("document.querySelector('#open-send').click()")
        tab_spl.eval("document.querySelector('#seg-public').click()")
        tab_spl.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
        tab_spl.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{spl_demo['dest1_token_account']}'; pa.dispatchEvent(new Event('input'));}}")
        tab_spl.eval("{const el=document.querySelector('#pay-amount'); el.value='0.4'; el.dispatchEvent(new Event('input'));}")
        tab_spl.wait_for("!document.querySelector('#withdraw').disabled", 15, "drain split enabled")
        tab_spl.eval("window.demoResult=null; window.splitReport=null; document.querySelector('#withdraw').click()")
        tab_spl.wait_for("!document.querySelector('#v-split').hidden", 120, "SPL withdrawal plan view")
        tab_spl.eval("document.querySelector('#split-confirm').click()")
        rep = tab_spl.wait_for("window.splitReport", 900, "SPL split withdrawal")
        assert rep["settled"] == [1, 2] and not rep["error"], rep
        tab_spl.wait_for("!document.querySelector('#v-receipt').hidden", 60, "split receipt")
        tab_spl.eval("document.querySelector('#receipt-done').click()")
        assert tab_spl.wait_for("window.hiddenBalance && window.hiddenBalance.notes.filter(n => n.status === 'unspent').length === 0 ? true : null", 60, "all SPL notes drained after the split")
        report["audits"]["drain_scenario"] = {"single_note_withdrawals": drained, "split_withdrawal_parts": 2, "spl_split_verify_cu": [r["verify_cu"] for r in rep["results"]]}
        report["status"] = "PASS"
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
        print(f"DRAIN SCENARIO PASSED: {len(drained)} leftover SPL notes withdrawn alone, then a 2-part SPL withdrawal", flush=True)
        return

    tab_spl.close(); stop_proc(c_spl); stop_proc(r_spl0); stop_proc(s_spl0)

    # Audit SPL vault conservation:
    # 8 prov + 1000 shield = 1008 units; outflows: 37 (tr37) + 200 + 37 (wd37) + 100 (wd0) = 374 units
    expected_spl_raw = (1008 - 374) * 1_000
    actual_spl_raw = int(rpc("getTokenAccountBalance", [spl_demo["vault"], {"commitment": "finalized"}])["value"]["amount"])
    assert actual_spl_raw == expected_spl_raw, f"SPL vault mismatch: {actual_spl_raw} vs {expected_spl_raw}"
    report["audits"]["spl_vault_raw"] = actual_spl_raw
    report["audits"]["spl_outstanding_units"] = 1008 - 374

    # Audit relayer privacy (D9 full scope): inspect ALL finalized relayer transactions across
    # funding_pk (fund+open), UPLOAD_ID (all 19*9=171 upload writes + 9 closes), and POOL_ID
    # (all 9 [ASC8, ASQ2] terminal verify txs, excluding user-signed AS2D deposits).
    user_pk = str(keys["user"].pubkey())
    funding_pk = str(keys["funding"].pubkey())
    seen_sigs = set()
    relayer_fund_txs = 0
    relayer_upload_close_txs = 0
    relayer_verify_txs = 0
    expiry_gaps = []
    for addr in (funding_pk, UPLOAD_ID, POOL_ID):
        sigs = rpc("getSignaturesForAddress", [addr, {"commitment": "finalized", "limit": 1000}])
        for row in sigs:
            sig = row["signature"]
            if sig in seen_sigs:
                continue
            seen_sigs.add(sig)
            tx = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
            if not tx:
                continue
            akeys = list(tx["transaction"]["message"]["accountKeys"])
            for grp in ("writable", "readonly"):
                akeys.extend(tx["meta"].get("loadedAddresses", {}).get(grp, []))
            ixs = tx["transaction"]["message"]["instructions"]
            # Check instruction kind:
            # Stage 1 fund+open has 3 system instructions paid by funding_pk (exclude initial 1-ix airdrop).
            is_fund = (akeys[0] == funding_pk and len(ixs) == 3)
            is_upload_or_close = any(akeys[ix["programIdIndex"]] == UPLOAD_ID for ix in ixs)
            is_verify = any(
                akeys[ix["programIdIndex"]] == POOL_ID
                and akeys[0] != str(keys["payer"].pubkey())
                and akeys[0] != user_pk
                and len(ix["data"]) > 400
                for ix in ixs
            )
            if is_fund:
                relayer_fund_txs += 1
                assert user_pk not in akeys, f"user pubkey leaked in fund tx {sig}"
            elif is_upload_or_close:
                relayer_upload_close_txs += 1
                assert user_pk not in akeys, f"user pubkey leaked in upload/close tx {sig}"
            elif is_verify:
                relayer_verify_txs += 1
                assert user_pk not in akeys, f"user pubkey leaked in verify tx {sig}"
                # V2-PIN-6 expiry: the Pool instruction carries expiry_slot at data[113+312..113+316].
                for ix in ixs:
                    if akeys[ix["programIdIndex"]] == POOL_ID and len(ix["data"]) > 400:
                        raw = b58dec(ix["data"])
                        assert raw[:4] == b"ASQ2", f"settlement magic {raw[:4]!r} in {sig}"
                        exp = struct.unpack("<I", raw[113 + 312:113 + 316])[0]
                        gap = exp - tx["slot"]
                        assert 0 <= gap <= 900, f"expiry {exp} vs settlement slot {tx['slot']} in {sig}"
                        expiry_gaps.append(gap)

    assert relayer_fund_txs == 8, f"expected 8 fund txs, got {relayer_fund_txs}"
    assert relayer_upload_close_txs == 160, f"expected 160 upload+close txs (8 * 20), got {relayer_upload_close_txs}"
    assert relayer_verify_txs == 8, f"expected 8 verify txs, got {relayer_verify_txs}"
    assert len(expiry_gaps) == 8, expiry_gaps
    report["audits"]["expiry"] = {"settlements": 8, "min_slots_before_expiry": min(expiry_gaps), "max_slots_before_expiry": max(expiry_gaps)}

    # Audit D3: zero secrets or linking identifiers in ALL retained flow-receipt files on disk.
    receipt_files = sorted(GATE_DIR.glob("receipts-*/*-flow-receipt-*.json"))
    assert len(receipt_files) > 0, "expected retained flow-receipt files"
    forbidden_keys = {"change_salt", "salt", "nullifier_key", "xwing_seed", "change_key", "refund_destination", "session", "verify_sig", "nullifier", "request", "attempt", "proof_seconds", "step_seconds", "phase_ms", "c1_ms", "c2_ms", "folded_ms"}
    for rf in receipt_files:
        raw_text = rf.read_text()
        parsed = json.loads(raw_text)
        def check_keys(obj, path="root"):
            if isinstance(obj, dict):
                leaked = forbidden_keys.intersection(obj.keys())
                assert not leaked, f"D3/R4 receipt leak in {rf.name} at {path}: {leaked}"
                for k, val in obj.items():
                    check_keys(val, f"{path}.{k}")
            elif isinstance(obj, list):
                for idx, val in enumerate(obj):
                    check_keys(val, f"{path}[{idx}]")
        check_keys(parsed)
        assert parsed.get("journal", "") == "", f"D3 journal leaked in {rf.name}"
    report["audits"]["receipts_audited"] = len(receipt_files)
    report["audits"]["receipt_secret_leaks"] = 0
    report["audits"]["relayer_txs_audited"] = relayer_fund_txs + relayer_upload_close_txs + relayer_verify_txs
    report["audits"]["relayer_tx_breakdown"] = {
        "fund": relayer_fund_txs,
        "upload_and_close": relayer_upload_close_txs,
        "verify": relayer_verify_txs,
    }
    report["audits"]["user_pubkey_leaks"] = 0

    # RELAYDEST: the RPC provider (the /demo/rpc proxy) must never receive a withdrawal destination.
    traces = sorted(GATE_DIR.glob("rpc-trace-*.log"))
    assert traces, "expected RPC trace files"
    trace_text = "".join(t.read_text(errors="replace") for t in traces)
    assert len(trace_text) > 0 and WD_DESTS, "empty RPC trace or no withdrawals recorded"
    exposed = [d for d in set(WD_DESTS) if d in trace_text]
    assert not exposed, f"withdrawal destination reached the RPC provider: {len(exposed)} address(es)"
    report["audits"]["destination_rpc_exposure"] = {
        "withdrawals": len(WD_DESTS), "distinct_destinations": len(set(WD_DESTS)),
        "rpc_requests_traced": trace_text.count("\n"), "requests_naming_a_destination": 0,
    }
    for t in traces:
        t.unlink()
    report["status"] = "PASS"

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print("ALL V2 WALLET E2E TESTS PASSED!", json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    main()
