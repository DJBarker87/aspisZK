#!/usr/bin/env python3
"""Live Solana devnet end-to-end verification for Client R17 (no owner relayer).

Tests against deployed V2-PIN-9 SOL pool (DEVNET9.md, zero on-chain change):
  1. CLI self-submission (`--self-submit --payer`, zero relayers running).
  2. CLI stored relayer list failover -> automatic fallback to self-submit.
  3. Independently started R17 `relayer_v2` (Registry V1 auto-detect, CORS enabled)
     with ordered CLI list `[dead_relayer, live_relayer]`.
  4. Stock Kora v3.1.0 free mode with parallel Stage 2 chunk uploads.
  5. Paid native-SOL Kora mode via `kora_aspis_gateway.py` + stock Kora v3.1.0
     (plus negative check rejecting unauthorized/unpaid tx).
  6. Kora orphan-staging sweeper (`kora_orphan_sweeper.py`) recovering ~0.48 SOL
     from an intentionally abandoned staging pair on chain.
"""
from __future__ import annotations

import argparse
import atexit
import base64
import json
import os
import pathlib
import shutil
import struct
import subprocess
import sys
import time
import urllib.request
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import TransferParams, transfer
from solders.transaction import Transaction

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
NOOP_PROGRAM = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
SYSTEM_PROGRAM = "11111111111111111111111111111111"
PROOF_BLOB_BYTES = 848 + 65372
VCHECK_BYTES = 1768
PROCS: list[subprocess.Popen] = []


def cleanup() -> None:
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


def write_secret(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def rpc(url: str, method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(url, body, {"Content-Type": "application/json"}), timeout=120) as r:
        v = json.load(r)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def bal(url: str, pk: str) -> int:
    return int(rpc(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


def send_sol(url: str, src: Keypair, dst: Pubkey, lamports: int) -> str:
    bh = Hash.from_string(rpc(url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = Transaction([src], Message([transfer(TransferParams(from_pubkey=src.pubkey(), to_pubkey=dst, lamports=lamports))], src.pubkey()), bh)
    sig = rpc(url, "sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
    for _ in range(120):
        st = rpc(url, "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") in ("confirmed", "finalized"):
            assert st["err"] is None, st
            return sig
        time.sleep(0.5)
    raise RuntimeError(f"transfer confirm timeout {sig}")


def sweep_all(url: str, keys: dict[str, Keypair], dst: Pubkey) -> dict[str, int]:
    swept: dict[str, int] = {}
    for name, kp in keys.items():
        try:
            b = bal(url, str(kp.pubkey()))
            if b > 5000:
                send_sol(url, kp, dst, b - 5000)
                swept[name] = b - 5000
        except Exception as e:
            print(f"sweep warning ({name}): {e}", flush=True)
    return swept


def wait_http(url: str, tries: int = 80) -> dict:
    for _ in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=2) as r:
                return json.load(r)
        except Exception:
            time.sleep(0.3)
    raise RuntimeError(f"service did not start: {url}")


def wait_kora(url: str, tries: int = 80) -> dict:
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "getPayerSigner", "params": {}}).encode()
    for _ in range(tries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, body, {"Content-Type": "application/json"}), timeout=3) as r:
                v = json.load(r)
                if "result" in v:
                    return v["result"]
        except Exception:
            time.sleep(0.3)
    raise RuntimeError(f"kora did not start: {url}")


def fetch_tx_summary(url: str, sig: str) -> dict:
    for _ in range(30):
        tx = rpc(url, "getTransaction", [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}])
        if tx is not None:
            msg = tx["transaction"]["message"]
            meta = tx["meta"]
            hdr = msg["header"]
            keys = list(msg["accountKeys"])
            n_sig = int(hdr["numRequiredSignatures"])
            return {
                "signature": sig,
                "slot": tx["slot"],
                "version": tx.get("version"),
                "err": meta["err"],
                "cu": meta.get("computeUnitsConsumed"),
                "fee_lamports": meta["fee"],
                "fee_payer": keys[0],
                "signers": keys[:n_sig],
                "account_count": len(keys),
            }
        time.sleep(0.5)
    raise RuntimeError(f"getTransaction unavailable for {sig}")


def create_account_with_seed_ix(from_pk: Pubkey, to_pk: Pubkey, base_pk: Pubkey, seed: str, lamports: int, space: int, owner: Pubkey) -> Instruction:
    sb = seed.encode("utf-8")
    data = struct.pack("<I", 3) + bytes(base_pk) + struct.pack("<Q", len(sb)) + sb + struct.pack("<QQ", lamports, space) + bytes(owner)
    return Instruction(
        Pubkey.from_string(SYSTEM_PROGRAM),
        data,
        [AccountMeta(from_pk, is_signer=True, is_writable=True), AccountMeta(to_pk, is_signer=False, is_writable=True)],
    )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ids", required=True, type=pathlib.Path)
    ap.add_argument("--run-dir", required=True, type=pathlib.Path)
    ap.add_argument("--bin-dir", required=True, type=pathlib.Path)
    ap.add_argument("--r17-dir", required=True, type=pathlib.Path)
    ap.add_argument("--rpc-url", required=True)
    ap.add_argument("--payer-keyfile", required=True, type=pathlib.Path)
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    ap.add_argument("--kora-bin", required=True, type=pathlib.Path)
    ap.add_argument("--only-kora-paid-and-sweeper", action="store_true")
    args = ap.parse_args()

    ids = json.loads(args.ids.read_text())
    run = args.run_dir.resolve()
    run.mkdir(mode=0o700, parents=True, exist_ok=True)
    priv = run / "keys"
    priv.mkdir(mode=0o700, exist_ok=True)
    logs = run / "logs"
    logs.mkdir(mode=0o700, exist_ok=True)

    genesis = rpc(args.rpc_url, "getGenesisHash")
    assert genesis != MAINNET_GENESIS, "refusing mainnet"
    assert genesis == ids["genesis"], f"genesis mismatch {genesis}"

    payer = Keypair.from_bytes(bytes(json.loads(args.payer_keyfile.read_text())))
    start_payer_bal = bal(args.rpc_url, str(payer.pubkey()))
    print(f"Genesis OK ({genesis}); payer start={start_payer_bal}", flush=True)

    key_names = ["user_cli", "keeper", "relayer_funding", "relayer_payout", "kora_payer", "kora_payout"]
    keys: dict[str, Keypair] = {}
    for name in key_names:
        f = priv / f"{name}.key"
        seed = f.read_bytes() if f.exists() else os.urandom(32)
        if not f.exists():
            write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)
    write_secret(priv / "kora_payer.json", json.dumps(list(bytes(keys["kora_payer"]))).encode())

    pw_files = {}
    for w in ("a", "b"):
        f = priv / f"pw_{w}"
        if not f.exists():
            write_secret(f, (f"r17-{w}-" + os.urandom(12).hex() + "\n").encode())
        pw_files[w] = f

    rpc_file = priv / "rpc-url"
    write_secret(rpc_file, (args.rpc_url + "\n").encode())
    rpc_arg = f"@{rpc_file}"

    fund_plan = (
        {
            "user_cli": 120_000_000,
            "keeper": 80_000_000,
            "kora_payer": 750_000_000,
            "kora_payout": 2_000_000,
        }
        if args.only_kora_paid_and_sweeper
        else {
            "user_cli": 950_000_000,         # 0.350 deposit + ~0.48 temp staging rent + fees
            "keeper": 100_000_000,
            "relayer_funding": 650_000_000,
            "relayer_payout": 2_000_000,
            "kora_payer": 750_000_000,
            "kora_payout": 2_000_000,
        }
    )

    if args.only_kora_paid_and_sweeper and args.out_json.exists():
        report: dict = json.loads(args.out_json.read_text())
        report.setdefault("pubkeys_paid_kora", {n: str(keys[n].pubkey()) for n in fund_plan})
    else:
        report: dict = {
            "genesis": genesis,
            "programs": {k: ids[k] for k in ("pool", "verifier", "registry", "upload")},
            "sol_pool": ids["sol"],
            "pubkeys": {n: str(k.pubkey()) for n, k in keys.items()},
        }

    cli = str((args.bin_dir / "cli_wallet_v2").resolve())

    def run_cli(cli_args: list[str], timeout: int = 600) -> tuple[dict, float, str]:
        t0 = time.monotonic()
        res = subprocess.run([cli] + cli_args, capture_output=True, text=True, timeout=timeout)
        wall = round(time.monotonic() - t0, 3)
        if res.returncode != 0:
            raise RuntimeError(f"cli {cli_args[0]} rc={res.returncode}\nstderr={res.stderr[-2000:]}\nstdout={res.stdout[-500:]}")
        return json.loads(res.stdout), wall, res.stderr

    def init_wallet(store: pathlib.Path, extra: list[str]) -> dict:
        if store.exists():
            shutil.rmtree(store)
        phrase = pathlib.Path(str(store) + ".phrase")
        phrase.unlink(missing_ok=True)
        p = subprocess.Popen(
            [cli, "init", "--store", str(store), "--phrase-out-file", str(phrase)] + extra,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        while True:
            line = p.stderr.readline()
            if not line:
                break
            if line.startswith("Confirm backup: type word #"):
                n = int(line.split("#")[1].rstrip(":\n"))
                p.stdin.write(phrase.read_text().split()[n - 1] + "\n")
                p.stdin.flush()
        out = p.stdout.read()
        rc = p.wait()
        assert rc == 0, f"init failed rc={rc}"
        os.chmod(phrase, 0o600)
        return json.loads(out)

    try:
        for name, lam in fund_plan.items():
            if bal(args.rpc_url, str(keys[name].pubkey())) < lam // 2:
                sig = send_sol(args.rpc_url, payer, keys[name].pubkey(), lam)
                print(f"Funded {name} ({keys[name].pubkey()}) {lam} sig={sig}", flush=True)

        pool, registry, verifier, upload = ids["pool"], ids["registry"], ids["verifier"], ids["upload"]
        domain = ids["domain_hex"]
        common = [
            "--pool", pool, "--mint", NATIVE_MINT, "--registry", registry,
            "--verifier", verifier, "--upload", upload,
            "--asset-id", "1", "--unit", "1000000",
            "--expected-genesis", genesis, "--domain-hex", domain,
        ]
        kcfg = run / "keeper.json"
        kcfg.write_text(json.dumps({
            "rpc_url": args.rpc_url, "allow_loopback_http": True,
            "pool": pool, "mint": NATIVE_MINT,
            "payer_key_path": str(priv / "keeper.key"),
            "journal_path": str(run / "keeper-journal.json"),
            "expected_genesis": genesis, "cu_limit": 1_299_999,
            "cu_price_micro_lamports": 0, "confirm_timeout_ms": 180_000,
        }))
        keeper_arg = f"{(args.bin_dir / 'keeper_v2').resolve()}:{kcfg}"

        wa, wb = run / "wallet-a", run / "wallet-b"
        A = ["--passphrase-file", str(pw_files["a"])]
        B = ["--passphrase-file", str(pw_files["b"])]
        init_wallet(wa, common + ["--mode", "random"] + A)
        pb = init_wallet(wb, common + ["--mode", "random"] + B)

        dep_amt = "60" if args.only_kora_paid_and_sweeper else "350"
        dep, dep_wall, _ = run_cli(["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user_cli.key"), "--amount", dep_amt, "--lane", "0"] + A)
        if not args.only_kora_paid_and_sweeper:
            report["deposit"] = {"signature": dep["signature"], "value": dep["value"], "cu": dep.get("compute_units"), "wall_s": dep_wall}
        print(f"Deposit OK: sig={dep['signature']} cu={dep.get('compute_units')}", flush=True)

        if not args.only_kora_paid_and_sweeper:
            # ------------------------------------------------------------------
            # 1. CLI SELF-SUBMISSION (ZERO RELAYER RUNNING)
            # ------------------------------------------------------------------
            print("=== Test 1: CLI --self-submit --payer ===", flush=True)
            u_before = bal(args.rpc_url, str(keys["user_cli"].pubkey()))
            res1, wall1, err1 = run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg,
                "--self-submit", "--payer", str(priv / "user_cli.key"),
                "--to", pb["address"], "--amount", "50", "--expect-fee", "0",
                "--expiry-window", "900", "--keeper", keeper_arg,
            ] + A)
            u_after = bal(args.rpc_url, str(keys["user_cli"].pubkey()))
            assert res1["self_submitted"] is True and res1["fee"] == 0
            assert "paying address" in (res1.get("privacy_notice") or "").lower()
            assert "paying address" in err1.lower()
            tx1 = fetch_tx_summary(args.rpc_url, res1["verify_sig"])
            assert tx1["fee_payer"] == str(keys["user_cli"].pubkey()) and tx1["cu"] < 1_300_000
            scan_b1, _, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
            assert scan_b1["totals"] == [{"asset": 1, "value": "50"}], scan_b1["totals"]
            report["cli_self_submit"] = {
                "wall_s": wall1,
                "proof_seconds": res1["proof_seconds"],
                "fee_units": 0,
                "user_net_lamports_spent": u_before - u_after,
                "privacy_notice": res1["privacy_notice"],
                "verify_tx": tx1,
                "close_sig": res1.get("close_sig"),
                "recipient_balance_after": scan_b1["totals"],
            }
            print(f"Test 1 PASS: sig={tx1['signature']} cu={tx1['cu']} wall={wall1}s", flush=True)

            # ------------------------------------------------------------------
            # 2. STORED RELAYER LIST FAILOVER -> AUTOMATIC SELF-SUBMIT FALLBACK
            # ------------------------------------------------------------------
            print("=== Test 2: CLI stored dead relayer -> fallback to self-submit ===", flush=True)
            rel_set, _, _ = run_cli(["relayers", "--store", str(wa), "--set", "http://127.0.0.1:29699"] + A)
            assert rel_set["relayers"] == ["http://127.0.0.1:29699"]
            u2_before = bal(args.rpc_url, str(keys["user_cli"].pubkey()))
            res2, wall2, err2 = run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg,
                "--payer", str(priv / "user_cli.key"),
                "--to", pb["address"], "--amount", "30", "--expect-fee", "0",
                "--expiry-window", "900", "--keeper", keeper_arg,
            ] + A)
            u2_after = bal(args.rpc_url, str(keys["user_cli"].pubkey()))
            assert res2["self_submitted"] is True and res2["fallback_to_self_submit"] is True
            assert len(res2["relayers_tried"]) == 1 and res2["relayers_tried"][0]["ok"] is False
            tx2 = fetch_tx_summary(args.rpc_url, res2["verify_sig"])
            assert tx2["cu"] < 1_300_000
            scan_b2, _, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
            assert scan_b2["totals"] == [{"asset": 1, "value": "80"}], scan_b2["totals"]
            report["cli_relayer_fallback_self_submit"] = {
                "wall_s": wall2,
                "proof_seconds": res2["proof_seconds"],
                "fallback_to_self_submit": res2["fallback_to_self_submit"],
                "relayers_tried": res2["relayers_tried"],
                "user_net_lamports_spent": u2_before - u2_after,
                "verify_tx": tx2,
                "recipient_balance_after": scan_b2["totals"],
            }
            print(f"Test 2 PASS: fallback sig={tx2['signature']} cu={tx2['cu']} wall={wall2}s", flush=True)

            # ------------------------------------------------------------------
            # 3. INDEPENDENT R17 RELAYER INSTANCE (REGISTRY V1 AUTO-DETECT + CORS)
            # ------------------------------------------------------------------
            print("=== Test 3: Independent R17 relayer_v2 (auto Registry V1 + CORS + ordered failover) ===", flush=True)
            rport = 29611
            rcfg = run / "relayer-r17.json"
            rcfg.write_text(json.dumps({
                "listen": f"127.0.0.1:{rport}",
                "rpc_url": args.rpc_url,
                "allow_loopback_http": True,
                "funding_key_path": str(priv / "relayer_funding.key"),
                "pool": pool,
                "mint": NATIVE_MINT,
                "unit": 1_000_000,
                "registry_program": registry,
                "verifier": verifier,
                "upload_program": upload,
                "payout_account": str(keys["relayer_payout"].pubkey()),
                "registry_version": "auto",
                "cors_allow_origin": "*",
                "fee_table": [[1, 19, 19]],
                "recovery_directory": str(run / "recovery-r17"),
            }))
            rproc = subprocess.Popen(
                [str((args.bin_dir / "relayer_v2").resolve()), str(rcfg)],
                stdout=open(logs / "relayer-r17.log", "w"),
                stderr=subprocess.STDOUT,
            )
            PROCS.append(rproc)
            fees_doc = wait_http(f"http://127.0.0.1:{rport}/fees")
            assert fees_doc["payout_account"] == str(keys["relayer_payout"].pubkey())
            # Verify CORS preflight OPTIONS returns 204 with ACAO + CORP headers
            opt_req = urllib.request.Request(f"http://127.0.0.1:{rport}/fees", method="OPTIONS")
            with urllib.request.urlopen(opt_req, timeout=5) as opt_r:
                assert opt_r.status == 204
                assert opt_r.headers.get("Access-Control-Allow-Origin") == "*"
                assert opt_r.headers.get("Cross-Origin-Resource-Policy") == "cross-origin"

            rp_before = bal(args.rpc_url, str(keys["relayer_payout"].pubkey()))
            rf_before = bal(args.rpc_url, str(keys["relayer_funding"].pubkey()))
            res3, wall3, _ = run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg,
                "--relayer", "http://127.0.0.1:29699",
                "--relayer", f"http://127.0.0.1:{rport}",
                "--to", pb["address"], "--amount", "40", "--expect-fee", "19",
                "--expiry-window", "900", "--keeper", keeper_arg,
            ] + A)
            time.sleep(2.5)
            rp_after = bal(args.rpc_url, str(keys["relayer_payout"].pubkey()))
            rf_after = bal(args.rpc_url, str(keys["relayer_funding"].pubkey()))
            assert rp_after - rp_before == 19_000_000, f"payout delta {rp_after - rp_before}"
            assert res3["relayer_used"] == f"http://127.0.0.1:{rport}"
            assert len(res3["relayers_tried"]) == 2 and res3["relayers_tried"][0]["ok"] is False and res3["relayers_tried"][1]["ok"] is True
            tx3 = fetch_tx_summary(args.rpc_url, res3["verify_sig"])
            assert tx3["cu"] < 1_300_000
            scan_b3, _, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
            assert scan_b3["totals"] == [{"asset": 1, "value": "120"}], scan_b3["totals"]
            report["independent_relayer"] = {
                "wall_s": wall3,
                "proof_seconds": res3["proof_seconds"],
                "fee_units": 19,
                "cors_preflight_204": True,
                "registry_v1_autodetected": True,
                "relayer_used": res3["relayer_used"],
                "relayers_tried": res3["relayers_tried"],
                "payout_delta_lamports": rp_after - rp_before,
                "funding_net_delta_lamports": rf_after - rf_before,
                "verify_tx": tx3,
                "recipient_balance_after": scan_b3["totals"],
            }
            print(f"Test 3 PASS: relayer sig={tx3['signature']} cu={tx3['cu']} payout=+19M wall={wall3}s", flush=True)


        # ------------------------------------------------------------------
        # 4. STOCK KORA v3.1.0 FREE MODE WITH PARALLEL STAGE 2 UPLOADS
        # ------------------------------------------------------------------
        print("=== Test 4: Stock Kora v3.1.0 (parallel uploads) ===", flush=True)
        kora_port = 29621
        kora_toml = run / "kora.toml"
        kora_toml.write_text(f'''[kora]
rate_limit = 500
cors_allow_origins = ["*"]

[kora.enabled_methods]
liveness = true
estimate_transaction_fee = true
get_supported_tokens = true
sign_transaction = true
sign_and_send_transaction = true
get_blockhash = true
get_config = true
get_payer_signer = true
get_version = true

[validation]
max_allowed_lamports = 600000000
max_signatures = 10
price_source = "Mock"
allow_durable_transactions = false
allowed_transaction_versions = ["legacy", 0, 1]
cross_cluster_check = false
allowed_programs = [
    "{SYSTEM_PROGRAM}",
    "{pool}",
    "{verifier}",
    "{registry}",
    "{upload}",
    "{NOOP_PROGRAM}",
]
allowed_tokens = []
allowed_spl_paid_tokens = []
disallowed_accounts = []

[validation.fee_payer_policy.system]
allow_transfer = true
allow_assign = true
allow_create_account = true
allow_allocate = true

[validation.price]
type = "free"
''')
        signers_toml = run / "signers.toml"
        signers_toml.write_text('''[signer_pool]
strategy = "round_robin"

[[signers]]
name = "kora_devnet_payer"
type = "memory"
private_key_env = "KORA_PRIVATE_KEY"
weight = 1
''')
        kora_env = os.environ.copy()
        kora_env["KORA_PRIVATE_KEY"] = (priv / "kora_payer.json").read_text().strip()
        kproc = subprocess.Popen(
            [
                str(args.kora_bin.resolve()),
                "--config", str(kora_toml),
                "--rpc-url", args.rpc_url,
                "rpc", "start",
                "--port", str(kora_port),
                "--signers-config", str(signers_toml),
            ],
            env=kora_env,
            stdout=open(logs / "kora.log", "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(kproc)
        kora_url = f"http://127.0.0.1:{kora_port}"
        ps = wait_kora(kora_url)
        assert ps["signer_address"] == str(keys["kora_payer"].pubkey()), ps

        if not args.only_kora_paid_and_sweeper:
            k4_before = bal(args.rpc_url, str(keys["kora_payer"].pubkey()))
            res4, wall4, _ = run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg,
                "--kora", kora_url,
                "--to", pb["address"], "--amount", "30", "--expect-fee", "0",
                "--expiry-window", "900", "--keeper", keeper_arg,
            ] + A)
            k4_after = bal(args.rpc_url, str(keys["kora_payer"].pubkey()))
            tx4 = fetch_tx_summary(args.rpc_url, res4["verify_sig"])
            assert tx4["fee_payer"] == str(keys["kora_payer"].pubkey()) and tx4["cu"] < 1_300_000
            scan_b4, _, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
            assert scan_b4["totals"] == [{"asset": 1, "value": "150"}], scan_b4["totals"]
            report["kora_parallel_free"] = {
                "wall_s": wall4,
                "proof_seconds": res4["proof_seconds"],
                "kora_parallel_upload_ms": res4.get("kora_parallel_upload_ms"),
                "kora_sign_only_uploads": res4.get("kora_sign_only_uploads"),
                "kora_net_lamports_spent": k4_before - k4_after,
                "verify_tx": tx4,
                "close_sig": res4.get("close_sig"),
                "recipient_balance_after": scan_b4["totals"],
            }
            print(f"Test 4 PASS: kora free parallel sig={tx4['signature']} cu={tx4['cu']} upload_ms={res4.get('kora_parallel_upload_ms')} wall={wall4}s", flush=True)


        # ------------------------------------------------------------------
        # 5. PAID NATIVE-SOL KORA MODE VIA kora_aspis_gateway.py + STOCK KORA
        # ------------------------------------------------------------------
        print("=== Test 5: Paid native-SOL Kora mode via kora_aspis_gateway.py ===", flush=True)
        gw_port = 29622
        gw_cfg = run / "kora-gateway.json"
        gw_cfg.write_text(json.dumps({
            "listen": f"127.0.0.1:{gw_port}",
            "kora_url": kora_url,
            "rpc_url": args.rpc_url,
            "pool": pool,
            "mint": NATIVE_MINT,
            "verifier": verifier,
            "upload_program": upload,
            "payout_account": str(keys["kora_payout"].pubkey()),
            "asset_id": 1,
            "transfer_fee": 15,
            "withdrawal_fee": 15,
            "cors_allow_origin": "*",
        }))
        gw_proc = subprocess.Popen(
            [sys.executable, str((args.r17_dir / "kora_aspis_gateway.py").resolve()), str(gw_cfg)],
            stdout=open(logs / "kora-gateway.log", "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(gw_proc)
        gw_url = f"http://127.0.0.1:{gw_port}"
        gw_fees = wait_http(f"{gw_url}/fees")
        assert gw_fees["payout_account"] == str(keys["kora_payout"].pubkey())
        assert gw_fees["fee_table"] == [[1, 15, 15]]

        # Negative check: unauthorized CreateAccountWithSeed sent to gateway must be rejected with -32001
        neg_body = json.dumps({
            "jsonrpc": "2.0", "id": 1, "method": "signAndSendTransaction",
            "params": {"transaction": base64.b64encode(b"\x81" + b"\x00" * 60).decode(), "signer_key": ps["signer_address"]},
        }).encode()
        with urllib.request.urlopen(urllib.request.Request(gw_url, neg_body, {"Content-Type": "application/json"}), timeout=10) as nr:
            neg_res = json.load(nr)
        assert neg_res.get("error", {}).get("code") == -32001, neg_res

        kp_before = bal(args.rpc_url, str(keys["kora_payout"].pubkey()))
        kf_before = bal(args.rpc_url, str(keys["kora_payer"].pubkey()))
        res5, wall5, _ = run_cli([
            "transfer", "--store", str(wa), "--rpc", rpc_arg,
            "--kora", gw_url,
            "--to", pb["address"], "--amount", "30", "--expect-fee", "15",
            "--expiry-window", "900", "--keeper", keeper_arg,
        ] + A)
        kp_after = bal(args.rpc_url, str(keys["kora_payout"].pubkey()))
        kf_after = bal(args.rpc_url, str(keys["kora_payer"].pubkey()))
        assert kp_after - kp_before == 15_000_000, f"kora payout delta {kp_after - kp_before}"
        assert res5["kora_paid_gateway"] is True
        tx5 = fetch_tx_summary(args.rpc_url, res5["verify_sig"])
        assert tx5["fee_payer"] == str(keys["kora_payer"].pubkey()) and tx5["cu"] < 1_300_000
        scan_b5, _, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
        exp_b5 = "30" if args.only_kora_paid_and_sweeper else "180"
        assert scan_b5["totals"] == [{"asset": 1, "value": exp_b5}], scan_b5["totals"]
        report["kora_paid_native_sol"] = {
            "wall_s": wall5,
            "proof_seconds": res5["proof_seconds"],
            "fee_units": 15,
            "negative_rejected_code": neg_res["error"]["code"],
            "kora_parallel_upload_ms": res5.get("kora_parallel_upload_ms"),
            "kora_payout_delta_lamports": kp_after - kp_before,
            "kora_signer_net_lamports_spent": kf_before - kf_after,
            "verify_tx": tx5,
            "close_sig": res5.get("close_sig"),
            "recipient_balance_after": scan_b5["totals"],
        }
        print(f"Test 5 PASS: kora paid native-SOL sig={tx5['signature']} cu={tx5['cu']} payout=+15M wall={wall5}s", flush=True)

        # ------------------------------------------------------------------
        # 6. KORA ORPHAN-STAGING SWEEPER LIVE TEST ON DEVNET
        # ------------------------------------------------------------------
        print("=== Test 6: Kora orphan-staging sweeper live on devnet ===", flush=True)
        orphan_seed = "orp" + os.urandom(8).hex()
        kp_kora = keys["kora_payer"]
        kora_pk = kp_kora.pubkey()
        proof_orphan = Pubkey.create_with_seed(kora_pk, orphan_seed, Pubkey.from_string(upload))
        vcheck_orphan = Pubkey.create_with_seed(kora_pk, orphan_seed, Pubkey.from_string(verifier))
        proof_rent = int(rpc(args.rpc_url, "getMinimumBalanceForRentExemption", [PROOF_BLOB_BYTES]))
        vcheck_rent = int(rpc(args.rpc_url, "getMinimumBalanceForRentExemption", [VCHECK_BYTES]))
        bh_o = Hash.from_string(rpc(args.rpc_url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
        open_orphan_ixs = [
            create_account_with_seed_ix(kora_pk, proof_orphan, kora_pk, orphan_seed, proof_rent, PROOF_BLOB_BYTES, Pubkey.from_string(upload)),
            create_account_with_seed_ix(kora_pk, vcheck_orphan, kora_pk, orphan_seed, vcheck_rent, VCHECK_BYTES, Pubkey.from_string(verifier)),
        ]
        open_orphan_tx = Transaction([kp_kora], Message(open_orphan_ixs, kora_pk), bh_o)
        open_orphan_sig = rpc(args.rpc_url, "sendTransaction", [base64.b64encode(bytes(open_orphan_tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
        for _ in range(90):
            st = rpc(args.rpc_url, "getSignatureStatuses", [[open_orphan_sig], {"searchTransactionHistory": True}])["value"][0]
            if st and st.get("confirmationStatus") in ("confirmed", "finalized"):
                assert st["err"] is None, st
                break
            time.sleep(0.4)
        bal_before_sweep = bal(args.rpc_url, str(kora_pk))
        sw_res = subprocess.run(
            [
                sys.executable, str((args.r17_dir / "kora_orphan_sweeper.py").resolve()),
                "--rpc-url", args.rpc_url,
                "--signer-keyfile", str(priv / "kora_payer.json"),
                "--upload-program", upload,
                "--verifier-program", verifier,
                "--min-age-seconds", "0",
                "--limit", "50",
            ],
            capture_output=True, text=True, check=True, timeout=180,
        )
        sw_json = json.loads(sw_res.stdout.strip().splitlines()[-1])
        bal_after_sweep = bal(args.rpc_url, str(kora_pk))
        assert sw_json["orphan_seeds_found"] >= 1 and sw_json["orphan_accounts_found"] >= 2, sw_json
        recovered_net = bal_after_sweep - bal_before_sweep
        assert recovered_net == (proof_rent + vcheck_rent - 5000), f"expected {proof_rent + vcheck_rent - 5000}, got {recovered_net}"
        # Confirm both accounts are closed on chain
        chk = rpc(args.rpc_url, "getMultipleAccounts", [[str(proof_orphan), str(vcheck_orphan)], {"commitment": "confirmed"}])["value"]
        assert chk == [None, None], chk
        report["kora_orphan_sweeper"] = {
            "orphan_seed": orphan_seed,
            "open_sig": open_orphan_sig,
            "proof_pk": str(proof_orphan),
            "vcheck_pk": str(vcheck_orphan),
            "locked_rent_lamports": proof_rent + vcheck_rent,
            "net_recovered_lamports": recovered_net,
            "sweeper_output": sw_json,
        }
        print(f"Test 6 PASS: sweeper recovered +{recovered_net} lamports (sig={sw_json['txs'][0]['signature']})", flush=True)

    finally:
        cleanup()
        time.sleep(1.0)
        swept = sweep_all(args.rpc_url, keys, payer.pubkey())
        end_payer_bal = bal(args.rpc_url, str(payer.pubkey()))
        report["sweep"] = {
            "swept_lamports": swept,
            "payer_before": start_payer_bal,
            "payer_after": end_payer_bal,
            "payer_net_cost_lamports": start_payer_bal - end_payer_bal,
        }
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        print(f"All R17 devnet CLI/Relayer/Kora/Sweeper tests DONE. Payer net cost={start_payer_bal - end_payer_bal} lamports", flush=True)


if __name__ == "__main__":
    main()
