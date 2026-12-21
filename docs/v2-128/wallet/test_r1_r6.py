#!/usr/bin/env python3
"""Live LiteSVM regression suite for REFEREE-RELAYER.md findings R1, R2, R4, and R6.

Uses fresh isolated throwaway sponsor keys for each R1 sub-test so cross-restart and
cross-process concurrent bursts verify exact admission counts ([200, 429, 429, 429]
and [200, 429, 429]) and on-chain lamport debit <= cap. Also verifies R6 (0o700
enforcement on pre-existing 0o775 recovery_dir and recovery_dir/status), R2 (/health
reporting retained_orphans == 0), and R4 (demo_server_v2.py returning HTTP 413 on
72,001-byte bodies and 400 on malformed Content-Length / Transfer-Encoding).

Usage:
  python3 test_r1_r6.py <gate_dir> <pin_elf_dir> <aux_elf_dir> <bins_dir> <web_dir> <server_py> <out_json>
"""
import atexit, base64, hashlib, http.client, json, os, pathlib, shutil, signal, socket, stat, struct, subprocess, sys, threading, time, urllib.request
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

RPC_PORT = int(os.environ.get("R1R6_RPC_PORT", "29940"))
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


def post_direct(port, path, body, ctype="application/json"):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=60)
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


def raw_http_send(port, raw_bytes, timeout=5.0):
    s = socket.create_connection(("127.0.0.1", port), timeout=timeout)
    s.settimeout(timeout)
    s.sendall(raw_bytes)
    chunks = []
    try:
        while True:
            d = s.recv(4096)
            if not d:
                break
            chunks.append(d)
    except Exception:
        pass
    s.close()
    return b"".join(chunks)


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


def un58(s):
    alpha = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    n = 0
    for c in s:
        n = n * 58 + alpha.index(c)
    return b"\0" * (len(s) - len(s.lstrip("1"))) + (n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b"")


def asne_payload(tag):
    p = bytearray([tag] * 152)
    p[0:4] = b"ASNE"
    p[4] = 2
    p[5] = 2
    p[6:8] = struct.pack(">H", 0)
    p[8:10] = struct.pack(">H", 1)
    p[10:12] = struct.pack(">H", 3)
    p[12:14] = struct.pack(">H", 112)
    p[14] = 0
    return bytes(p)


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

    keys = {n: Keypair() for n in ["payer", "governance", "funding", "user", "payout", "attacker", "sp_restart", "sp_replica", "sp_tiny"]}
    for n, kp in keys.items():
        write_secret(priv / f"{n}.key", bytes(kp)[:32])
    rpc_file = gate / "rpc.url"
    rpc_file.write_text(RPC_URL)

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
    for n, lam in (("payer", 200_000_000_000), ("funding", 50_000_000_000), ("user", 50_000_000_000),
                   ("payout", 5_000_000_000), ("attacker", 20_000_000_000),
                   ("sp_restart", 10_000_000_000), ("sp_replica", 10_000_000_000), ("sp_tiny", 10_000_000_000)):
        wait_finalized(rpc("requestAirdrop", [str(keys[n].pubkey()), lam]))

    reg_hash = hashlib.sha256((aux_elf / "aspis_registry.so").read_bytes()).hexdigest()
    ver_hash = hashlib.sha256((pin_elf / "aspis_r1_cost_probe_program.so").read_bytes()).hexdigest()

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

    mint_pk = Pubkey.from_string(spl_demo["mint"])
    master_pk = Pubkey.from_string(spl_demo["pool_account"])
    vault_pk = Pubkey.from_string(spl_demo["vault"])
    pool_pk = Pubkey.from_string(POOL_ID)
    tok_pk = Pubkey.from_string(TOKEN_PROGRAM_ID)
    cb_pk = Pubkey.from_string(COMPUTE_BUDGET_ID)
    att_kp = keys["attacker"]
    att_pk = att_kp.pubkey()
    funded_ata = create_spl_account_and_mint(keys["payer"], mint_pk, att_pk, 50_000).pubkey()
    tiny_ata = create_spl_account_and_mint(keys["payer"], mint_pk, att_pk, 1_000).pubkey()

    base_as2d_54 = target_lane_pk = target_page0_pk = None
    for row in rpc("getSignaturesForAddress", [spl_demo["pool_account"], {"commitment": "finalized", "limit": 100}]):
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
    assert base_as2d_54
    live_seq = struct.unpack_from("<Q", base64.b64decode(rpc("getAccountInfo", [str(target_lane_pk), {"encoding": "base64", "commitment": "confirmed"}])["value"]["data"][0]), 80)[0]

    def build_msg(sp_pk, src_ata, tag):
        cur_seq = struct.unpack_from("<Q", base64.b64decode(rpc("getAccountInfo", [str(target_lane_pk), {"encoding": "base64", "commitment": "confirmed"}])["value"]["data"][0]), 80)[0]
        data = bytes(base_as2d_54) + struct.pack("<HQ", 152, cur_seq) + asne_payload(tag)
        ix_dep = Instruction(pool_pk, data, [
            AccountMeta(master_pk, False, False), AccountMeta(target_lane_pk, False, True),
            AccountMeta(target_page0_pk, False, True), AccountMeta(mint_pk, False, False),
            AccountMeta(src_ata, False, True), AccountMeta(att_pk, True, False),
            AccountMeta(vault_pk, False, True), AccountMeta(tok_pk, False, False),
        ])
        ix_lim = Instruction(cb_pk, bytes([2]) + struct.pack("<I", 1_000_000), [])
        ix_prc = Instruction(cb_pk, bytes([3]) + struct.pack("<Q", 100_000), [])
        bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
        return bytes([0x80]) + bytes(MessageV0.try_compile(sp_pk, [ix_lim, ix_prc, ix_dep], [], bh))

    def broadcast(raw_msg, sp_hex, usig):
        wire = bytes([2]) + bytes.fromhex(sp_hex) + usig + raw_msg
        wait_finalized(rpc("sendTransaction", [base64.b64encode(wire).decode(), {"encoding": "base64", "skipPreflight": False}]))

    results = {}

    # === R1a: Fresh sponsor across 4 sequential restarts (cap=200,000, cost=110,000) ===
    sp_r = keys["sp_restart"]
    sp_r_cfg = gate / "cosign-r1-restart.json"
    sp_r_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{RPC_PORT + 1}", "rpc_url": RPC_URL,
        "deposit_sponsor_key_path": str(priv / "sp_restart.key"),
        "pool": POOL_ID, "mint": spl_demo["mint"], "asset_id": 77, "unit": 1000,
        "limits": {"cosign_per_hour": 50, "cosign_spend_lamports_per_hour": 200_000},
    }, indent=2))
    bal_before = rpc("getBalance", [str(sp_r.pubkey()), {"commitment": "finalized"}])["value"]
    restart_statuses = []
    granted = []
    for i in range(4):
        pr, _ = start_service(bins / "cosigner_v2", sp_r_cfg, RPC_PORT + 1, gate / f"r1-restart-{i}.log")
        rm = build_msg(sp_r.pubkey(), funded_ata, 10 + i)
        usig = bytes(att_kp.sign_message(rm))
        sc, sb = post_direct(RPC_PORT + 1, "/cosign-deposit", json.dumps({"message": rm.hex(), "user_signature": usig.hex()}).encode())
        restart_statuses.append(sc)
        if sc == 200:
            granted.append((rm, json.loads(sb)["signature"], usig))
        stop_proc(pr)
    for rm, sp_hex, usig in granted:
        broadcast(rm, sp_hex, usig)
    bal_after = rpc("getBalance", [str(sp_r.pubkey()), {"commitment": "finalized"}])["value"]
    spent_restart = bal_before - bal_after
    assert restart_statuses == [200, 429, 429, 429], f"R1 restart bypass: {restart_statuses}"
    assert spent_restart <= 200_000, f"R1 restart overspent: {spent_restart}"
    st_dir = priv / "cosign-state"
    st_file = st_dir / f"{sp_r.pubkey()}.json"
    st_lock = st_dir / f"{sp_r.pubkey()}.lock"
    modes = {
        "dir": oct(stat.S_IMODE(st_dir.stat().st_mode)),
        "state": oct(stat.S_IMODE(st_file.stat().st_mode)),
        "lock": oct(stat.S_IMODE(st_lock.stat().st_mode)),
    }
    assert modes == {"dir": "0o700", "state": "0o600", "lock": "0o600"}, f"bad cosign-state modes: {modes}"
    results["R1_cross_restart_fresh_sponsor"] = {
        "statuses": restart_statuses,
        "spent_lamports": spent_restart,
        "cap_lamports": 200_000,
        "modes": modes,
    }
    print("R1 restart OK:", results["R1_cross_restart_fresh_sponsor"], flush=True)

    # === R1b: Fresh sponsor across 3 concurrent cosigner_v2 processes ===
    sp_c = keys["sp_replica"]
    ports = [RPC_PORT + 2, RPC_PORT + 3, RPC_PORT + 4]
    procs = []
    for idx, pt in enumerate(ports):
        cfg_p = gate / f"cosign-r1-rep-{idx}.json"
        cfg_p.write_text(json.dumps({
            "listen": f"127.0.0.1:{pt}", "rpc_url": RPC_URL,
            "deposit_sponsor_key_path": str(priv / "sp_replica.key"),
            "pool": POOL_ID, "mint": spl_demo["mint"], "asset_id": 77, "unit": 1000,
            "limits": {"cosign_per_hour": 50, "cosign_spend_lamports_per_hour": 200_000},
        }, indent=2))
        pr, _ = start_service(bins / "cosigner_v2", cfg_p, pt, gate / f"r1-rep-{idx}.log")
        procs.append(pr)
    bal_before = rpc("getBalance", [str(sp_c.pubkey()), {"commitment": "finalized"}])["value"]
    out = [None] * 3
    bar = threading.Barrier(3)
    def hit(idx):
        rm = build_msg(sp_c.pubkey(), funded_ata, 50 + idx)
        usig = bytes(att_kp.sign_message(rm))
        bar.wait()
        sc, sb = post_direct(ports[idx], "/cosign-deposit", json.dumps({"message": rm.hex(), "user_signature": usig.hex()}).encode())
        out[idx] = (sc, rm, json.loads(sb) if sc == 200 else None, usig)
    ts = [threading.Thread(target=hit, args=(i,)) for i in range(3)]
    for t in ts: t.start()
    for t in ts: t.join()
    for pr in procs:
        stop_proc(pr)
    for sc, rm, body, usig in out:
        if sc == 200:
            broadcast(rm, body["signature"], usig)
    bal_after = rpc("getBalance", [str(sp_c.pubkey()), {"commitment": "finalized"}])["value"]
    rep_statuses = sorted(r[0] for r in out)
    spent_rep = bal_before - bal_after
    assert rep_statuses == [200, 429, 429], f"R1 replica bypass: {rep_statuses}"
    assert spent_rep <= 200_000, f"R1 replica overspent: {spent_rep}"
    results["R1_cross_process_fresh_sponsor"] = {
        "statuses_sorted": rep_statuses,
        "spent_lamports": spent_rep,
        "cap_lamports": 200_000,
    }
    print("R1 replica OK:", results["R1_cross_process_fresh_sponsor"], flush=True)

    # === R1c: Fresh tiny_ata across 3 concurrent cosigner_v2 processes (huge cap) ===
    sp_t = keys["sp_tiny"]
    tports = [RPC_PORT + 5, RPC_PORT + 6, RPC_PORT + 7]
    tprocs = []
    for idx, pt in enumerate(tports):
        cfg_p = gate / f"cosign-r1-tiny-{idx}.json"
        cfg_p.write_text(json.dumps({
            "listen": f"127.0.0.1:{pt}", "rpc_url": RPC_URL,
            "deposit_sponsor_key_path": str(priv / "sp_tiny.key"),
            "pool": POOL_ID, "mint": spl_demo["mint"], "asset_id": 77, "unit": 1000,
            "limits": {"cosign_per_hour": 50, "cosign_spend_lamports_per_hour": 10_000_000},
        }, indent=2))
        pr, _ = start_service(bins / "cosigner_v2", cfg_p, pt, gate / f"r1-tiny-{idx}.log")
        tprocs.append(pr)
    tout = [None] * 3
    tbar = threading.Barrier(3)
    def hit_t(idx):
        rm = build_msg(sp_t.pubkey(), tiny_ata, 80 + idx)
        usig = bytes(att_kp.sign_message(rm))
        tbar.wait()
        sc, _ = post_direct(tports[idx], "/cosign-deposit", json.dumps({"message": rm.hex(), "user_signature": usig.hex()}).encode())
        tout[idx] = sc
    ts = [threading.Thread(target=hit_t, args=(i,)) for i in range(3)]
    for t in ts: t.start()
    for t in ts: t.join()
    for pr in tprocs:
        stop_proc(pr)
    assert sorted(tout) == [200, 429, 429], f"R1 tiny_ata replica bypass: {tout}"
    results["R1_tiny_ata_cross_process"] = {"statuses_sorted": sorted(tout)}
    print("R1 tiny_ata OK:", results["R1_tiny_ata_cross_process"], flush=True)

    # === R2 (/health) & R6 (pre-existing 0o775 recovery_dir and status chmodded to 0o700) ===
    rec_dir = gate / "rec-r6"
    st_sub = rec_dir / "status"
    st_sub.mkdir(parents=True)
    os.chmod(rec_dir, 0o775)
    os.chmod(st_sub, 0o775)
    rel_cfg = gate / "relayer-r6.json"
    rel_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{RPC_PORT + 8}", "rpc_url": RPC_URL,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID, "mint": spl_demo["mint"], "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": str(keys["payout"].pubkey()), "fee_table": [[77, 37, 37]],
        "recovery_directory": str(rec_dir),
    }, indent=2))
    rproc, health = start_service(bins / "relayer_v2", rel_cfg, RPC_PORT + 8, gate / "relayer-r6.log", health_path="/health")
    rec_mode = oct(stat.S_IMODE(rec_dir.stat().st_mode))
    st_mode = oct(stat.S_IMODE(st_sub.stat().st_mode))
    stop_proc(rproc)
    assert health == {"retained_orphans": 0, "status": "ok"}, f"unexpected /health: {health}"
    assert rec_mode == "0o700" and st_mode == "0o700", f"R6 failed: rec={rec_mode} st={st_mode}"
    results["R2_health_and_R6_modes"] = {"health": health, "recovery_dir_mode": rec_mode, "status_dir_mode": st_mode}
    print("R2/R6 OK:", results["R2_health_and_R6_modes"], flush=True)

    # === R4: demo_server_v2.py returns HTTP 413 on oversized body and 400 on malformed framing ===
    dcfg = gate / "demo-r4.json"
    dcfg.write_text(json.dumps({
        "port": RPC_PORT + 9, "web": str(web), "run": str(spl_run), "rpc_url_file": str(rpc_file),
        "receipts": str(gate / "receipts"), "relayer": f"127.0.0.1:{RPC_PORT + 8}",
        "public_hosts": ["127.0.0.1"], "setup_binary": str(bins / "setup_v2"), "cluster": "localnet",
        "limits": {"relay_read": [100, 200], "submit": [10, 20], "checkpoint": [10, 20], "rpc": [100, 200], "send": [20, 40], "receipt": [20, 40]},
    }, indent=2))
    dproc = subprocess.Popen([sys.executable, str(server_py), str(dcfg)], stdout=open(gate / "demo-r4.log", "w"), stderr=subprocess.STDOUT)
    PROCS.append(dproc)
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{RPC_PORT + 9}/demo/index.html", timeout=2) as r:
                if r.status == 200:
                    break
        except Exception:
            time.sleep(0.2)
    r413 = raw_http_send(RPC_PORT + 9, b"POST /relay/submit/async HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: 72001\r\n\r\n" + b"X" * 64)
    r400_cl = raw_http_send(RPC_PORT + 9, b"POST /relay/submit/async HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: notanumber\r\n\r\n")
    r400_te = raw_http_send(RPC_PORT + 9, b"POST /relay/submit/async HTTP/1.1\r\nHost: 127.0.0.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n")
    stop_proc(dproc)
    line413 = r413.splitlines()[0].decode("utf-8", "replace")
    line400_cl = r400_cl.splitlines()[0].decode("utf-8", "replace")
    line400_te = r400_te.splitlines()[0].decode("utf-8", "replace")
    assert "413" in line413, f"expected 413, got {line413}"
    assert "400" in line400_cl and "400" in line400_te, f"expected 400, got {line400_cl} / {line400_te}"
    results["R4_demo_server_status_codes"] = {
        "oversized_72001": line413,
        "invalid_content_length": line400_cl,
        "chunked_transfer_encoding": line400_te,
    }
    print("R4 demo server OK:", results["R4_demo_server_status_codes"], flush=True)

    out_json.write_text(json.dumps(results, indent=2) + "\n")
    print("TEST_R1_R6 COMPLETE:", json.dumps(results, indent=2), flush=True)


if __name__ == "__main__":
    main()
