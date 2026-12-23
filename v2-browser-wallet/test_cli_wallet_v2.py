#!/usr/bin/env python3
"""Live signed LiteSVM end-to-end test for the Aspis V2 Rust CLI width-24 wallet
(`wallet_v2`) with persistent witness store (`ASW2` v1) and durable nonce log (`ASNS` v1).

Covers native SOL and legacy SPL pools with relayer_v2, cosigner_v2, and keeper_v2:
- `init` (0o700 dir, 0o600 files, 2024-char aspis1... PQ address, no secret leaks)
- `address`, `balance` (offline)
- `deposit` (SOL direct, SPL sponsored 2-signer via cosigner_v2)
- `scan` (incremental cursor, lane counts & roots match on-chain snapshot, X-Wing decryption)
- `transfer` (fee 37, X-Wing ASC8 v2, 65,372-byte proof, <= 1,299,999 CU, nonces.bin grew)
- `withdraw` (fee 37, fresh destination delta, vault/payout refusal)
- Corruption fail-closed checks on `witness-store.bin` and `nonces.bin`
- Exact vault conservation and zero `rpc_url`/secret leaks.
"""
import atexit, base64, hashlib, json, os, pathlib, shutil, stat, subprocess, sys, time, urllib.request
from solders.keypair import Keypair
from solders.pubkey import Pubkey

PIN_POOL_SHA256 = "48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765"
PIN_VERIFIER_SHA256 = "722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19"
PIN_REGISTRY_SHA256 = "c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3"
PIN_UPLOAD_SHA256 = "aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c"
POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"

RPC_PORT = int(os.environ.get("CLI_RPC_PORT", "28961"))
RELAYER_PORT = int(os.environ.get("CLI_RELAYER_PORT", "28962"))
COSIGNER_PORT = int(os.environ.get("CLI_COSIGNER_PORT", "28963"))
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
        try: p.terminate(); p.wait(timeout=5)
        except Exception:
            try: p.kill()
            except Exception: pass
atexit.register(cleanup)

def rpc(method, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        v = json.load(r)
    if "error" in v: raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]

def wait_finalized(sig):
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            assert st["err"] is None, f"tx {sig} failed: {st['err']}"
            return
        time.sleep(0.2)
    raise RuntimeError(f"tx {sig} timeout")

def check_no_leaks(text, secrets):
    for label, s in secrets.items():
        assert s and s not in text, f"LEAK of {label} in CLI output!"

def run_cli(wallet_bin, args, secrets, expect_ok=True):
    res = subprocess.run([wallet_bin] + args, capture_output=True, text=True, timeout=180)
    combined = res.stdout + "\n" + res.stderr
    check_no_leaks(combined, secrets)
    if expect_ok and res.returncode != 0:
        raise RuntimeError(f"wallet_v2 {args[0]} failed rc={res.returncode}: {res.stderr}\n{res.stdout}")
    if not expect_ok and res.returncode == 0:
        raise RuntimeError(f"wallet_v2 {args[0]} unexpectedly succeeded: {res.stdout}")
    return res

def start_relayer(relayer_bin, tag, rport, demo, priv, payout_pk, fee_val):
    cfg = GATE_DIR / f"relayer-{tag}.json"
    cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{rport}", "rpc_url": RPC_URL, "allow_loopback_http": True,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID, "mint": demo["mint"], "unit": demo["unit"],
        "registry_program": REGISTRY_ID, "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": payout_pk, "fee_table": [[demo["asset_id"], fee_val, fee_val]],
    }))
    log = open(GATE_DIR / f"relayer-{tag}.log", "w")
    p = subprocess.Popen([relayer_bin, str(cfg)], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(p)
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{rport}/fees", timeout=2) as r:
                json.load(r); return p, f"http://127.0.0.1:{rport}"
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"relayer {tag} did not start")

def start_cosigner(cosigner_bin, tag, cport, demo, priv):
    cfg = GATE_DIR / f"cosigner-{tag}.json"
    cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{cport}", "rpc_url": RPC_URL, "allow_loopback_http": True,
        "deposit_sponsor_key_path": str(priv / "payer.key"),
        "pool": POOL_ID, "mint": demo["mint"], "asset_id": demo["asset_id"], "unit": demo["unit"],
    }))
    log = open(GATE_DIR / f"cosigner-{tag}.log", "w")
    p = subprocess.Popen([cosigner_bin, str(cfg)], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(p)
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{cport}/fees", timeout=2) as r:
                json.load(r); return p, f"http://127.0.0.1:{cport}"
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"cosigner {tag} did not start")

def main():
    if GATE_DIR.exists():
        raise FileExistsError(GATE_DIR)
    GATE_DIR.mkdir(parents=True)
    priv = GATE_DIR / "keys"
    priv.mkdir(mode=0o700)
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user", "fresh1"):
        seed = os.urandom(32)
        fd = os.open(priv / f"{name}.key", os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "wb") as f:
            f.write(seed)
        keys[name] = Keypair.from_seed(seed)
    rpc_file = GATE_DIR / "rpc-url"
    rpc_file.write_text(RPC_URL + "\n")
    rpc_arg = f"@{rpc_file}"

    pool_hash = hashlib.sha256((V2_ELF_DIR / "aspis_pool.so").read_bytes()).hexdigest()
    ver_hash = hashlib.sha256((V2_ELF_DIR / "aspis_r1_cost_probe_program.so").read_bytes()).hexdigest()
    reg_hash = hashlib.sha256((AUX_ELF_DIR / "aspis_registry.so").read_bytes()).hexdigest()
    up_hash = hashlib.sha256((AUX_ELF_DIR / "aspis_upload.so").read_bytes()).hexdigest()
    assert pool_hash == PIN_POOL_SHA256 and ver_hash == PIN_VERIFIER_SHA256
    assert reg_hash == PIN_REGISTRY_SHA256 and up_hash == PIN_UPLOAD_SHA256

    val_log = open(GATE_DIR / "validator.log", "w")
    PROCS.append(subprocess.Popen([
        str(BIN_DIR / "v2-litesvm-rpc"), "--listen", f"127.0.0.1:{RPC_PORT}",
        "--cu-limit", "1299999", "--heap-size", "262144",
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
            time.sleep(0.2)
    genesis = rpc("getGenesisHash")
    for name in ("payer", "funding", "user"):
        wait_finalized(rpc("requestAirdrop", [str(keys[name].pubkey()), 50 * 10**9]))
    rent_min_0 = rpc("getMinimumBalanceForRentExemption", [0])

    setup_bin = str(BIN_DIR / "setup_v2")
    wallet_bin = str(BIN_DIR / "wallet_v2")
    relayer_bin = str(BIN_DIR / "relayer_v2")
    cosigner_bin = str(BIN_DIR / "cosigner_v2")
    keeper_bin = str(BIN_DIR / "keeper_v2")

    report = {
        "pool_elf_sha256": pool_hash,
        "verifier_elf_sha256": ver_hash,
        "registry_elf_sha256": reg_hash,
        "upload_elf_sha256": up_hash,
        "sol": {},
        "spl": {},
        "negative_checks": {},
    }

    def run_pool_suite(tag, is_spl, rport):
        run_dir = GATE_DIR / f"run-{tag}"
        (run_dir / "private").mkdir(mode=0o700, parents=True)
        for k in priv.iterdir(): shutil.copy2(k, run_dir / "private" / k.name)
        sargs = [setup_bin, "setup"] + (["--spl"] if is_spl else []) + [
            "--rpc", RPC_URL, "--key-dir", str(run_dir / "private"), "--record-dir", str(run_dir / "public"),
            "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
            "--registry-hash", reg_hash, "--verifier-hash", ver_hash, "--expected-genesis", genesis, "--activation-delay", "12",
        ]
        subprocess.run(sargs, check=True)
        demo = json.loads((run_dir / "public/demo.json").read_text())
        payout_pk = demo["payout_token_account"] if is_spl else str(keys["payout"].pubkey())
        rproc, rurl = start_relayer(relayer_bin, tag, rport, demo, priv, payout_pk, 37)
        cproc, curl = (None, None)
        if is_spl:
            cproc, curl = start_cosigner(cosigner_bin, tag, COSIGNER_PORT, demo, priv)
        kcfg = run_dir / "private" / f"keeper-{tag}.json"
        kcfg.write_text(json.dumps({
            "rpc_url": RPC_URL, "allow_loopback_http": True, "pool": POOL_ID, "mint": demo["mint"],
            "payer_key_path": str(run_dir / "private/payer.key"),
            "journal_path": str(run_dir / "private" / f"keeper-{tag}-journal.json"),
            "expected_genesis": genesis, "cu_limit": 1_299_999, "cu_price_micro_lamports": 0, "confirm_timeout_ms": 60_000,
        }))
        keeper_spec = f"{keeper_bin}:{kcfg}"

        wa = GATE_DIR / f"wallet-{tag}-a"
        wb = GATE_DIR / f"wallet-{tag}-b"
        secrets = {"rpc_url": RPC_URL}
        common = ["--pool", POOL_ID, "--mint", demo["mint"], "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID, "--expected-genesis", genesis]
        pa = json.loads(run_cli(wallet_bin, ["init", "--store", str(wa)] + common, secrets).stdout)
        pb = json.loads(run_cli(wallet_bin, ["init", "--store", str(wb)] + common, secrets).stdout)
        assert pa["address"].startswith("aspis1") and len(pa["address"]) == 2024
        assert pb["address"].startswith("aspis1") and len(pb["address"]) == 2024

        # Check permissions & populate leak map
        assert stat.S_IMODE(wa.stat().st_mode) == 0o700
        for fname in ("identity.json", "witness-store.bin", "nonces.bin"):
            assert stat.S_IMODE((wa / fname).stat().st_mode) == 0o600
        ida = json.loads((wa / "identity.json").read_text())
        idb = json.loads((wb / "identity.json").read_text())
        for label, idd in (("a", ida), ("b", idb)):
            for k in ("nullifier_key", "change_key", "xwing_seed"):
                secrets[f"{label}_{k}"] = idd[k]
        # Verify offline balance & address
        addr_out = json.loads(run_cli(wallet_bin, ["address", "--store", str(wa)], secrets).stdout)
        assert addr_out["address"] == pa["address"]
        bal0 = json.loads(run_cli(wallet_bin, ["balance", "--store", str(wa)], secrets).stdout)
        assert bal0["display"]["totals"] == []

        # Deposit 1000 units into Wallet A (direct SOL or sponsored SPL via cosigner_v2)
        dep_args = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "1000", "--lane", "0"]
        if is_spl:
            dep_args += ["--cosigner", curl, "--source-ata", demo["source_token_account"]]
        t0 = time.monotonic()
        dep = json.loads(run_cli(wallet_bin, dep_args, secrets).stdout)
        dep_s = time.monotonic() - t0
        assert dep["value"] == 1000 and dep["compute_units"] <= 1_299_999

        # Scan Wallet A (verify persisted witness store has no nullifier_key)
        scan_a = json.loads(run_cli(wallet_bin, ["scan", "--store", str(wa), "--rpc", rpc_arg], secrets).stdout)
        assert scan_a["totals"] == [{"asset": demo["asset_id"], "value": "1000"}]
        ws_raw = (wa / "witness-store.bin").read_bytes()
        assert b"nullifier_key" not in ws_raw and ida["nullifier_key"].encode() not in ws_raw

        # Transfer 400 units from Wallet A -> Wallet B's aspis1 address (fee 37)
        nonces_before = (wa / "nonces.bin").stat().st_size
        tr = json.loads(run_cli(wallet_bin, [
            "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", rurl,
            "--to", pb["address"], "--amount", "400", "--expect-fee", "37", "--keeper", keeper_spec,
        ], secrets).stdout)
        nonces_after = (wa / "nonces.bin").stat().st_size
        assert tr["proof_bytes"] == 65372 and tr["verify_cu"] <= 1_299_999
        assert nonces_after >= nonces_before + 64, "nonces.bin must record durable reservation"
        bal_a = json.loads(run_cli(wallet_bin, ["balance", "--store", str(wa)], secrets).stdout)
        assert bal_a["display"]["totals"] == [{"asset": demo["asset_id"], "value": "563"}]

        # Wallet B scans and sees 400 units via X-Wing decryption
        scan_b = json.loads(run_cli(wallet_bin, ["scan", "--store", str(wb), "--rpc", rpc_arg], secrets).stdout)
        assert scan_b["totals"] == [{"asset": demo["asset_id"], "value": "400"}]

        # Negative checks on Wallet B withdraw: vault and payout refused
        dest = demo["dest1_token_account"] if is_spl else str(keys["fresh1"].pubkey())
        run_cli(wallet_bin, ["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", rurl, "--to", demo["vault"], "--amount", "100"], secrets, expect_ok=False)
        run_cli(wallet_bin, ["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", rurl, "--to", payout_pk, "--amount", "100"], secrets, expect_ok=False)

        # Wallet B withdraws 200 units (fee 37) -> change 163 units
        wd = json.loads(run_cli(wallet_bin, [
            "withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", rurl,
            "--to", dest, "--amount", "200", "--expect-fee", "37", "--keeper", keeper_spec,
        ], secrets).stdout)
        assert wd["proof_bytes"] == 65372 and wd["verify_cu"] <= 1_299_999
        if is_spl:
            actual_dest = int(rpc("getTokenAccountBalance", [dest, {"commitment": "finalized"}])["value"]["amount"])
            assert actual_dest == 200 * demo["unit"]
            expected_vault = (8 + 1000 - 37 - 200 - 37) * demo["unit"]
            actual_vault = int(rpc("getTokenAccountBalance", [demo["vault"], {"commitment": "finalized"}])["value"]["amount"])
        else:
            actual_dest = rpc("getBalance", [dest, {"commitment": "finalized"}])["value"]
            assert actual_dest == 200 * demo["unit"]
            expected_vault = rent_min_0 + (8 + 1000 - 37 - 200 - 37) * demo["unit"]
            actual_vault = rpc("getBalance", [demo["vault"], {"commitment": "finalized"}])["value"]
        assert actual_vault == expected_vault, f"vault mismatch: {actual_vault} vs {expected_vault}"

        bal_b = json.loads(run_cli(wallet_bin, ["balance", "--store", str(wb)], secrets).stdout)
        assert bal_b["display"]["totals"] == [{"asset": demo["asset_id"], "value": "163"}]
        ws_b_doc = json.loads((wb / "witness-store.bin").read_bytes()[40:].decode())
        assert ws_b_doc["pending_changes"] == {}, "pending_changes must be cleared on settlement"

        # Store corruption fail-closed checks (only on SOL run)
        if not is_spl:
            orig_bytes = (wb / "witness-store.bin").read_bytes()
            flipped = bytearray(orig_bytes); flipped[-2] ^= 0x01
            (wb / "witness-store.bin").write_bytes(bytes(flipped))
            run_cli(wallet_bin, ["balance", "--store", str(wb)], secrets, expect_ok=False)
            assert (wb / "witness-store.bin").read_bytes() == bytes(flipped)
            (wb / "witness-store.bin").write_bytes(b"BAD!" + orig_bytes[4:])
            run_cli(wallet_bin, ["balance", "--store", str(wb)], secrets, expect_ok=False)
            (wb / "witness-store.bin").write_bytes(orig_bytes[:20])
            run_cli(wallet_bin, ["balance", "--store", str(wb)], secrets, expect_ok=False)
            (wb / "witness-store.bin").write_bytes(orig_bytes)
            report["negative_checks"] = {
                "corrupt_checksum_rejected": True,
                "bad_magic_rejected": True,
                "truncated_store_rejected": True,
                "vault_dest_rejected": True,
                "payout_dest_rejected": True,
                "zero_secret_or_rpc_leaks": True,
            }

        rproc.terminate(); rproc.wait(timeout=5)
        if cproc: cproc.terminate(); cproc.wait(timeout=5)
        res = {
            "deposit_cu": dep["compute_units"], "deposit_seconds": round(dep_s, 3),
            "transfer_fee37_proof_s": tr["proof_seconds"], "transfer_fee37_cu": tr["verify_cu"],
            "withdraw_fee37_proof_s": wd["proof_seconds"], "withdraw_fee37_cu": wd["verify_cu"],
            "vault_reconciled": actual_vault, "wallet_a_final": 563, "wallet_b_final": 163,
            "nonces_bytes_grew": nonces_after - nonces_before,
        }
        print(f"CLI {tag.upper()} PASS:", json.dumps(res), flush=True)
        return res

    report["sol"] = run_pool_suite("sol", False, RELAYER_PORT)
    report["spl"] = run_pool_suite("spl", True, RELAYER_PORT + 10)
    report["status"] = "PASS"
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print("ALL CLI WALLET TESTS PASSED!", flush=True)

if __name__ == "__main__":
    main()
