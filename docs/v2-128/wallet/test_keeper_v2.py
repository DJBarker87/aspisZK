#!/usr/bin/env python3
"""Live LiteSVM E2E and negative test suite for `keeper_v2` (SOL and SPL pools)
and `relayer_v2` persistent `submit_per_hour` window across restarts.

Runs against the pinned V2-PIN-5 Option B3 Pool ELF (48502802...) and Verifier
ELF (72256713...) in a local LiteSVM 0.16.0 JSON-RPC server (sigverify=true,
strict 1,299,999 CU cap). Throwaway keys only; zero network transactions.

Usage:
  test_keeper_v2.py <gate_dir> <v2_elf_dir> <aux_elf_dir> <noop_so> <bin_dir> <out_json>
"""
import atexit, base64, hashlib, json, os, pathlib, shutil, stat, struct, subprocess, sys, time, urllib.error, urllib.request
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import MessageV0
from solders.pubkey import Pubkey
from solders.transaction import VersionedTransaction

PIN_POOL_SHA256 = "48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765"
PIN_VERIFIER_SHA256 = "722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19"

POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
LOADER_V3 = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
BPF_LOADER_2 = "BPFLoader2111111111111111111111111111111111"

RPC_PORT = int(os.environ.get("K2_RPC_PORT", "28919"))
FAUCET_PORT = int(os.environ.get("K2_FAUCET_PORT", "29919"))
GOSSIP_PORT = int(os.environ.get("K2_GOSSIP_PORT", "28019"))
HEALTH_PORT_SOL = int(os.environ.get("K2_HEALTH_SOL_PORT", "28921"))
HEALTH_PORT_SPL = int(os.environ.get("K2_HEALTH_SPL_PORT", "28922"))
RELAYER_PORT = int(os.environ.get("K2_RELAYER_PORT", "28923"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"

GATE_DIR = pathlib.Path(sys.argv[1]).resolve()
V2_ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
AUX_ELF_DIR = pathlib.Path(sys.argv[3]).resolve()
NOOP_SO = pathlib.Path(sys.argv[4]).resolve()
BIN_DIR = pathlib.Path(sys.argv[5]).resolve()
OUT_JSON = pathlib.Path(sys.argv[6]).resolve()

PROCS = []


def cleanup():
    for p in reversed(PROCS):
        try:
            p.terminate()
            p.wait(timeout=5)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass


atexit.register(cleanup)


def stop_proc(p):
    if p in PROCS:
        PROCS.remove(p)
    try:
        p.terminate()
        p.wait(timeout=8)
    except Exception:
        try:
            p.kill()
        except Exception:
            pass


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


def write_funded_account(acct_dir: pathlib.Path, pubkey_str: str, lamports: int):
    acct = {
        "pubkey": pubkey_str,
        "account": {
            "lamports": lamports,
            "data": ["", "base64"],
            "owner": "11111111111111111111111111111111",
            "executable": False,
            "rentEpoch": 0,
            "space": 0,
        },
    }
    (acct_dir / f"{pubkey_str}.json").write_text(json.dumps(acct))


def find_elf(directory: pathlib.Path, names):
    for n in names:
        p = directory / n
        if p.exists():
            return p
    raise FileNotFoundError(f"none of {names} found in {directory}")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_keeper_once(keeper_bin: str, cfg_path: pathlib.Path, expect_ok=True):
    res = subprocess.run([keeper_bin, "once", str(cfg_path)], capture_output=True, text=True, timeout=60)
    if expect_ok and res.returncode != 0:
        raise RuntimeError(f"keeper_v2 once failed (rc={res.returncode}): {res.stderr}")
    if not expect_ok and res.returncode == 0:
        raise RuntimeError(f"keeper_v2 once unexpectedly succeeded: {res.stdout}")
    return res


def get_master_info(master_pk: str):
    acc = rpc("getAccountInfo", [master_pk, {"encoding": "base64", "commitment": "finalized"}])["value"]
    raw = base64.b64decode(acc["data"][0])
    assert len(raw) == 384 and raw[:4] == b"ASM8" and raw[4] == 4
    next_seq = struct.unpack_from("<Q", raw, 40)[0]
    has_cp = raw[49] == 1
    last_seqs = list(struct.unpack_from("<8Q", raw, 320))
    return next_seq, has_cp, last_seqs


def inject_spl_deposit(key_dir: pathlib.Path, demo: dict, amount: int, lane: int, owner_hex: str):
    payer = Keypair.from_seed((key_dir / "payer.key").read_bytes()[:32])
    user = Keypair.from_seed((key_dir / "user.key").read_bytes()[:32])
    pool = Pubkey.from_string(POOL_ID)
    master = Pubkey.from_string(demo["pool_account"])
    lane_pk = Pubkey.from_string(demo["lanes"][lane])
    lane_raw = base64.b64decode(rpc("getAccountInfo", [str(lane_pk), {"encoding": "base64", "commitment": "finalized"}])["value"]["data"][0])
    leaf_idx = struct.unpack_from("<Q", lane_raw, 80)[0]
    page_num = leaf_idx // 128
    next_page_num = (leaf_idx + 1) // 128
    cur_page = Pubkey.find_program_address([b"aspis-pool-root-page-v1", bytes(lane_pk), struct.pack("<Q", page_num)], pool)[0]
    data = bytearray(64)
    data[0:4] = b"AS2D"
    data[4] = 2
    data[6] = 24
    data[8:48] = bytes.fromhex(owner_hex)
    struct.pack_into("<I", data, 48, amount)
    data[52] = lane
    struct.pack_into("<H", data, 54, 0)
    struct.pack_into("<Q", data, 56, leaf_idx)
    accs = [AccountMeta(master, False, False), AccountMeta(lane_pk, False, True)]
    if next_page_num != page_num:
        next_page = Pubkey.find_program_address([b"aspis-pool-root-page-v1", bytes(lane_pk), struct.pack("<Q", next_page_num)], pool)[0]
        accs.extend([AccountMeta(cur_page, False, False), AccountMeta(next_page, False, True)])
    else:
        accs.append(AccountMeta(cur_page, False, True))
    accs.extend([
        AccountMeta(Pubkey.from_string(demo["mint"]), False, False),
        AccountMeta(Pubkey.from_string(demo["source_token_account"]), False, True),
        AccountMeta(user.pubkey(), True, False),
        AccountMeta(Pubkey.from_string(demo["vault"]), False, True),
        AccountMeta(Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), False, False),
    ])
    if leaf_idx == 0 or next_page_num != page_num:
        accs.extend([AccountMeta(payer.pubkey(), True, True), AccountMeta(Pubkey.from_string("11111111111111111111111111111111"), False, False)])
    cu_ix = Instruction(Pubkey.from_string("ComputeBudget111111111111111111111111111111"), bytes([2]) + struct.pack("<I", 1_299_999), [])
    dep_ix = Instruction(pool, bytes(data), accs)
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    msg = MessageV0.try_compile(payer.pubkey(), [cu_ix, dep_ix], [], bh)
    tx = VersionedTransaction(msg, [payer, user])
    sig = rpc("sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
    wait_finalized(sig)
    return sig


def inject_deposit(setup_bin: str, key_dir: pathlib.Path, demo: dict, asset_id: int, amount: int, lane: int, owner_hex: str, genesis: str, is_spl=False):
    if is_spl:
        return inject_spl_deposit(key_dir, demo, amount, lane, owner_hex)
    cmd = [
        setup_bin, "inject-deposit",
        "--rpc", RPC_URL,
        "--key-dir", str(key_dir),
        "--pool", POOL_ID,
        "--mint", demo["mint"],
        "--asset-id", str(asset_id),
        "--owner-hex", owner_hex,
        "--amount", str(amount),
        "--lane", str(lane),
        "--expected-genesis", genesis,
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if res.returncode != 0:
        raise RuntimeError(f"inject-deposit failed: {res.stdout}\n{res.stderr}")
    return res.stdout.strip()


def run_pool_tests(label: str, is_spl: bool, health_port: int, setup_bin: str, keeper_bin: str, genesis: str, key_dir: pathlib.Path, reg_hash: str, ver_hash: str):
    run_dir = GATE_DIR / f"run-{label}"
    priv = run_dir / "private"
    priv.mkdir(mode=0o700, parents=True, exist_ok=True)
    for kname in ("payer.key", "governance.key", "funding.key", "payout.key", "user.key"):
        shutil.copy2(key_dir / kname, priv / kname)
        os.chmod(priv / kname, 0o600)

    # Set up pool using setup_v2 (AS2I + 8x AS2D + initial AS2C checkpoint 0).
    setup_cmd = [
        setup_bin, "setup",
        "--rpc", RPC_URL,
        "--key-dir", str(priv),
        "--record-dir", str(run_dir / "public"),
        "--pool", POOL_ID,
        "--registry", REGISTRY_ID,
        "--verifier", VERIFIER_ID,
        "--upload", UPLOAD_ID,
        "--registry-hash", reg_hash,
        "--verifier-hash", ver_hash,
        "--expected-genesis", genesis,
        "--activation-delay", "12",
    ]
    if is_spl:
        setup_cmd.append("--spl")
    res_setup = subprocess.run(setup_cmd, capture_output=True, text=True, timeout=180)
    if res_setup.returncode != 0:
        raise RuntimeError(f"setup_v2 {label} failed: {res_setup.stdout}\n{res_setup.stderr}")
    demo = json.loads((run_dir / "public/demo.json").read_text())
    mint = demo["mint"]
    master = demo["pool_account"]
    asset_id = 77 if is_spl else 1
    results = {}

    next_seq, has_cp, last_seqs = get_master_info(master)
    assert has_cp and next_seq == 1, f"{label}: unexpected initial master {has_cp} {next_seq}"

    # Owner key = canonical zero-ish 40-byte M31[10] (value 1 in limb 0).
    owner_hex = struct.pack("<10I", 1, 0, 0, 0, 0, 0, 0, 0, 0, 0).hex()

    # 1. No progress -> skip without submitting.
    jdir = GATE_DIR / f"journal-{label}"
    jpath = jdir / "keeper.json"
    cfg_path = priv / "keeper.json"
    cfg = {
        "rpc_url": RPC_URL,
        "pool": POOL_ID,
        "mint": mint,
        "payer_key_path": str(priv / "payer.key"),
        "journal_path": str(jpath),
        "expected_genesis": genesis,
        "cu_limit": 1_299_999,
        "cu_price_micro_lamports": 0,
        "confirm_timeout_ms": 30_000,
        "interval_ms": 200,
        "health_listen": f"127.0.0.1:{health_port}",
    }
    write_secret(cfg_path, json.dumps(cfg).encode())
    r_np = run_keeper_once(keeper_bin, cfg_path)
    j_np = json.loads(r_np.stdout.strip().splitlines()[-1])
    assert j_np["outcome"] == "no_progress" and j_np["next_sequence"] == 1, j_np
    results["no_progress_initial"] = j_np

    # Verify strict 0o700 dir / 0o600 journal (no records yet, lock exists).
    dir_mode = stat.S_IMODE(os.stat(jdir).st_mode)
    assert dir_mode == 0o700, f"expected 0o700 journal dir, got {oct(dir_mode)}"
    results["journal_dir_mode"] = oct(dir_mode)

    # 2. Inject one AS2D v2 deposit on lane 0, run `keeper_v2 once` -> publishes checkpoint 1.
    inject_deposit(setup_bin, priv, demo, asset_id, 50, 0, owner_hex, genesis, is_spl=is_spl)
    r_cp1 = run_keeper_once(keeper_bin, cfg_path)
    j_cp1 = json.loads(r_cp1.stdout.strip().splitlines()[-1])
    assert j_cp1["outcome"] == "finalized" and j_cp1["sequence"] == 1, j_cp1
    assert isinstance(j_cp1["cu"], int) and 0 < j_cp1["cu"] < 1_299_999, j_cp1
    file_mode = stat.S_IMODE(os.stat(jpath).st_mode)
    assert file_mode == 0o600, f"expected 0o600 journal file, got {oct(file_mode)}"
    results["checkpoint_1"] = j_cp1
    results["journal_file_mode"] = oct(file_mode)

    # 3. Run `once` again -> no_progress at next_sequence 2.
    r_np2 = run_keeper_once(keeper_bin, cfg_path)
    j_np2 = json.loads(r_np2.stdout.strip().splitlines()[-1])
    assert j_np2["outcome"] == "no_progress" and j_np2["next_sequence"] == 2, j_np2

    # 4. Negative: genesis mismatch fails closed, state unchanged.
    bad_gen_cfg = priv / "keeper-bad-gen.json"
    cfg_bg = dict(cfg, expected_genesis="11111111111111111111111111111111")
    write_secret(bad_gen_cfg, json.dumps(cfg_bg).encode())
    r_bg = run_keeper_once(keeper_bin, bad_gen_cfg, expect_ok=False)
    assert "GenesisMismatch" in r_bg.stderr, r_bg.stderr
    assert get_master_info(master)[0] == 2
    results["genesis_mismatch_rejected"] = True

    # 5. Negative: corrupt journal fails closed, state unchanged.
    bad_jpath = jdir / "corrupt.json"
    write_secret(bad_jpath, b'{"magic":"ASJ24V1","version":1,"sha256":"' + b"0" * 64 + b'","payload":"e30="}')
    bad_j_cfg = priv / "keeper-bad-j.json"
    write_secret(bad_j_cfg, json.dumps(dict(cfg, journal_path=str(bad_jpath))).encode())
    r_bj = run_keeper_once(keeper_bin, bad_j_cfg, expect_ok=False)
    assert "InvalidJournal" in r_bj.stderr, r_bj.stderr
    assert get_master_info(master)[0] == 2
    results["corrupt_journal_rejected"] = True

    # 6. Daemon `run` mode with loopback /health: inject deposit on lane 3, wait for automatic cp 2.
    klog_path = GATE_DIR / f"keeper-{label}.log"
    klog = open(klog_path, "w")
    kproc = subprocess.Popen([keeper_bin, "run", str(cfg_path)], stdout=klog, stderr=subprocess.STDOUT)
    PROCS.append(kproc)
    health_url = f"http://127.0.0.1:{health_port}/health"
    for _ in range(40):
        try:
            with urllib.request.urlopen(health_url, timeout=2) as r:
                h = json.load(r)
                if h.get("ticks", 0) >= 1:
                    break
        except Exception:
            time.sleep(0.1)
    else:
        raise RuntimeError(f"keeper_v2 daemon {label} /health never responded")

    inject_deposit(setup_bin, priv, demo, asset_id, 25, 3, owner_hex, genesis, is_spl=is_spl)
    final_health = None
    for _ in range(80):
        with urllib.request.urlopen(health_url, timeout=2) as r:
            h = json.load(r)
        if h.get("total_finalized", 0) >= 1 and h.get("last_sequence") == 2:
            final_health = h
            break
        time.sleep(0.15)
    stop_proc(kproc)
    klog.close()
    assert final_health is not None, f"daemon {label} did not finalize checkpoint 2"
    assert get_master_info(master)[0] == 3
    results["daemon_checkpoint_2"] = final_health

    # 7. Leak audit: neither stdout, stderr, journal, nor /health may contain RPC_URL or raw payer key bytes.
    payer_key = key_dir / "payer.key"
    payer_hex = payer_key.read_bytes()[:32].hex()
    combined = (
        r_np.stdout + r_np.stderr + r_cp1.stdout + r_cp1.stderr +
        r_np2.stdout + r_np2.stderr + r_bg.stderr + r_bj.stderr +
        jpath.read_text() + klog_path.read_text() + json.dumps(final_health)
    )
    assert RPC_URL not in combined, "RPC_URL leaked in keeper_v2 output/journal"
    assert payer_hex not in combined.lower(), "payer secret leaked in keeper_v2 output/journal"
    results["secret_and_url_leaks"] = 0

    return results, demo, priv


def test_relayer_submit_window_persistence(relayer_bin: str, demo: dict, priv: pathlib.Path, genesis: str):
    rec = GATE_DIR / "relayer-persist-rec"
    rec.mkdir(mode=0o700, parents=True, exist_ok=True)
    state_path = rec / "submit-window.json"
    now_ms = int(time.time() * 1000)
    # Pre-seed an exhausted submit_per_hour=1 window on disk.
    write_secret(state_path, json.dumps({
        "version": 1,
        "window_start_ms": now_ms,
        "submits": 1,
        "start_funding_total": 100_000_000,
    }).encode())
    rcfg = {
        "listen": f"127.0.0.1:{RELAYER_PORT}",
        "rpc_url": RPC_URL,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID,
        "mint": demo["mint"],
        "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID,
        "upload_program": UPLOAD_ID,
        "payout_account": str(Keypair().pubkey()),
        "fee_table": [[demo["asset_id"], 37, 37]],
        "unit": demo["unit"],
        "recovery_directory": str(rec),
        "limits": {"max_in_flight": 1, "submit_per_hour": 1, "spend_lamports_per_hour": 10_000_000_000},
    }
    rcfg_path = GATE_DIR / "relayer-persist.json"
    write_secret(rcfg_path, json.dumps(rcfg).encode())
    rlog = open(GATE_DIR / "relayer-persist.log", "w")
    rproc = subprocess.Popen([relayer_bin, str(rcfg_path)], stdout=rlog, stderr=subprocess.STDOUT)
    PROCS.append(rproc)
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{RELAYER_PORT}/health", timeout=2) as r:
                json.load(r)
                break
        except Exception:
            time.sleep(0.1)
    else:
        raise RuntimeError("relayer_v2 failed to start with persisted submit window")

    # Submitting a bogus payload must hit HTTP 429 immediately from persisted submit_per_hour=1.
    req = urllib.request.Request(
        f"http://127.0.0.1:{RELAYER_PORT}/submit/async",
        data=b"AS2REL01" + b"\x00" * 64,
        headers={"Content-Type": "application/octet-stream"},
        method="POST",
    )
    status = None
    try:
        with urllib.request.urlopen(req, timeout=5) as r:
            status = r.status
    except urllib.error.HTTPError as e:
        status = e.code
    stop_proc(rproc)
    rlog.close()
    assert status == 429, f"expected 429 from persisted submit window across restart, got {status}"
    assert stat.S_IMODE(os.stat(state_path).st_mode) == 0o600
    assert stat.S_IMODE(os.stat(rec).st_mode) == 0o700

    # Corrupt submit-window.json must cause relayer_v2 to fail closed on startup.
    write_secret(state_path, b"{corrupt")
    res_bad = subprocess.run([relayer_bin, str(rcfg_path)], capture_output=True, text=True, timeout=10)
    assert res_bad.returncode != 0, "relayer_v2 unexpectedly booted on corrupt submit-window.json"

    return {
        "persisted_rate_limit_status": status,
        "corrupt_state_exit_nonzero": True,
        "dir_mode": oct(stat.S_IMODE(os.stat(rec).st_mode)),
        "file_mode": oct(stat.S_IMODE(os.stat(state_path).st_mode)),
    }


def wait_finalized(sig: str):
    for _ in range(100):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            if st.get("err") is not None:
                raise RuntimeError(f"airdrop {sig} failed: {st['err']}")
            return
        time.sleep(0.1)
    raise RuntimeError(f"airdrop {sig} timed out")


def main():
    if GATE_DIR.exists():
        shutil.rmtree(GATE_DIR)
    GATE_DIR.mkdir(mode=0o700, parents=True)

    pool_so = find_elf(V2_ELF_DIR, ["aspis_pool.so", "pool.so"])
    verifier_so = find_elf(V2_ELF_DIR, ["aspis_r1_cost_probe_program.so", "five.so", "verifier.so"])
    registry_so = find_elf(AUX_ELF_DIR, ["aspis_registry.so"])
    upload_so = find_elf(AUX_ELF_DIR, ["aspis_upload.so"])
    pool_hash = sha256_file(pool_so)
    ver_hash = sha256_file(verifier_so)
    reg_hash = sha256_file(registry_so)
    assert pool_hash == PIN_POOL_SHA256, f"pool ELF hash mismatch: {pool_hash}"
    assert ver_hash == PIN_VERIFIER_SHA256, f"verifier ELF hash mismatch: {ver_hash}"

    key_dir = GATE_DIR / "keys"
    key_dir.mkdir(mode=0o700, parents=True)
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user"):
        seed = os.urandom(32)
        write_secret(key_dir / f"{name}.key", seed)
        keys[name] = Keypair.from_seed(seed)

    litesvm_bin = str(BIN_DIR / "v2-litesvm-rpc")
    setup_bin = str(BIN_DIR / "setup_v2")
    keeper_bin = str(BIN_DIR / "keeper_v2")
    relayer_bin = str(BIN_DIR / "relayer_v2")

    vlog = open(GATE_DIR / "validator.log", "w")
    vproc = subprocess.Popen(
        [
            litesvm_bin,
            "--listen", f"127.0.0.1:{RPC_PORT}",
            "--cu-limit", "1299999",
            "--heap-size", "262144",
            "--program", f"{POOL_ID}:{pool_so}",
            "--program", f"{VERIFIER_ID}:{verifier_so}",
            "--program", f"{REGISTRY_ID}:{registry_so}",
            "--program", f"{UPLOAD_ID}:{upload_so}",
            "--program", f"{NOOP_ID}:{NOOP_SO}",
        ],
        stdout=vlog,
        stderr=subprocess.STDOUT,
    )
    PROCS.append(vproc)
    for _ in range(120):
        try:
            if rpc("getHealth") == "ok":
                break
        except Exception:
            time.sleep(0.2)
    else:
        raise RuntimeError("v2-litesvm-rpc failed to start")
    genesis = rpc("getGenesisHash")
    for name, sol in [("payer", 50), ("funding", 50), ("user", 50)]:
        wait_finalized(rpc("requestAirdrop", [str(keys[name].pubkey()), sol * 10**9]))

    sol_res, sol_demo, sol_priv = run_pool_tests("sol", False, HEALTH_PORT_SOL, setup_bin, keeper_bin, genesis, key_dir, reg_hash, ver_hash)
    spl_res, _spl_demo, _spl_priv = run_pool_tests("spl", True, HEALTH_PORT_SPL, setup_bin, keeper_bin, genesis, key_dir, reg_hash, ver_hash)
    persist_res = test_relayer_submit_window_persistence(relayer_bin, sol_demo, sol_priv, genesis)

    out = {
        "pool_elf_sha256": PIN_POOL_SHA256,
        "verifier_elf_sha256": PIN_VERIFIER_SHA256,
        "sol": sol_res,
        "spl": spl_res,
        "relayer_submit_window_persistence": persist_res,
        "status": "PASS",
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
