#!/usr/bin/env python3
"""Devnet PIN-9 tests for CLI self-submission, second independent relayer, and Kora paymaster.

Runs against the live V2-PIN-9 devnet SOL pool (DEVNET9.md) through a loopback RPC forwarder
(never prints or logs any upstream RPC URL or private key). Funds fresh throwaway keys from
the devnet payer and sweeps every remaining lamport back at the end.
"""
from __future__ import annotations

import argparse
import atexit
import base64
import json
import os
import pathlib
import shutil
import subprocess
import sys
import time
import urllib.request
from solders.hash import Hash
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import TransferParams, transfer
from solders.transaction import Transaction

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
NOOP_PROGRAM = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
SYSTEM_PROGRAM = "11111111111111111111111111111111"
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
    if "error" in v:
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
            n_ro_sig = int(hdr["numReadonlySignedAccounts"])
            n_ro_unsig = int(hdr["numReadonlyUnsignedAccounts"])
            acct_rows = []
            for idx, k in enumerate(keys):
                is_sig = idx < n_sig
                is_rw = (idx < n_sig - n_ro_sig) if is_sig else (idx < len(keys) - n_ro_unsig)
                acct_rows.append({"index": idx, "pubkey": k, "signer": is_sig, "writable": is_rw})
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
                "accounts": acct_rows,
                "programs_invoked": sorted({keys[ix["programIdIndex"]] for ix in msg["instructions"]}),
            }
        time.sleep(0.5)
    raise RuntimeError(f"getTransaction unavailable for {sig}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ids", required=True, type=pathlib.Path)
    ap.add_argument("--run-dir", required=True, type=pathlib.Path)
    ap.add_argument("--bin-dir", required=True, type=pathlib.Path)
    ap.add_argument("--rpc-url", required=True)
    ap.add_argument("--payer-keyfile", required=True, type=pathlib.Path)
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    ap.add_argument("--kora-bin", type=pathlib.Path, default=None)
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

    key_names = ["user_cli", "keeper", "relayer1_funding", "relayer1_payout", "relayer2_funding", "relayer2_payout"]
    if args.kora_bin:
        key_names.append("kora_payer")
    keys: dict[str, Keypair] = {}
    for name in key_names:
        f = priv / f"{name}.key"
        seed = f.read_bytes() if f.exists() else os.urandom(32)
        if not f.exists():
            write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)

    # Also write JSON array format for Kora signer if needed
    if args.kora_bin:
        write_secret(priv / "kora_payer.json", json.dumps(list(bytes(keys["kora_payer"]))).encode())

    pw_files = {}
    for w in ("a", "b"):
        f = priv / f"pw_{w}"
        if not f.exists():
            write_secret(f, (f"relayfacts-{w}-" + os.urandom(12).hex() + "\n").encode())
        pw_files[w] = f

    rpc_file = priv / "rpc-url"
    write_secret(rpc_file, (args.rpc_url + "\n").encode())
    rpc_arg = f"@{rpc_file}"

    fund_plan = {
        "user_cli": 900_000_000,         # 0.300 deposit + ~0.48 temporary staging rent + fees
        "keeper": 100_000_000,
        "relayer1_funding": 650_000_000,
        "relayer1_payout": 2_000_000,
        "relayer2_funding": 650_000_000,
        "relayer2_payout": 2_000_000,
    }
    if args.kora_bin:
        fund_plan["kora_payer"] = 700_000_000

    report: dict = {
        "genesis": genesis,
        "programs": {k: ids[k] for k in ("pool", "verifier", "registry", "upload")},
        "sol_pool": ids["sol"],
        "pubkeys": {n: str(k.pubkey()) for n, k in keys.items()},
    }

    cli = str((args.bin_dir / "cli_wallet_v2").resolve())

    def run_cli(cli_args: list[str], timeout: int = 600) -> tuple[dict, float]:
        t0 = time.monotonic()
        res = subprocess.run([cli] + cli_args, capture_output=True, text=True, timeout=timeout)
        wall = round(time.monotonic() - t0, 3)
        if res.returncode != 0:
            raise RuntimeError(f"cli {cli_args[0]} rc={res.returncode}\nstderr={res.stderr[-2000:]}\nstdout={res.stdout[-500:]}")
        return json.loads(res.stdout), wall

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
                print(f"Funded {name} ({keys[name].pubkey()}) {lam} lamports sig={sig}", flush=True)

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
        pa = init_wallet(wa, common + ["--mode", "random"] + A)
        pb = init_wallet(wb, common + ["--mode", "random"] + B)

        # Deposit 300 units (0.300 SOL) from user_cli
        dep, dep_wall = run_cli(["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user_cli.key"), "--amount", "300", "--lane", "0"] + A)
        report["deposit"] = {"signature": dep["signature"], "value": dep["value"], "cu": dep.get("compute_units"), "wall_s": dep_wall}
        print(f"Deposit OK: sig={dep['signature']} cu={dep.get('compute_units')}", flush=True)

        # ------------------------------------------------------------------
        # 1A. CLI SELF-SUBMISSION (ZERO RELAYER RUNNING)
        # ------------------------------------------------------------------
        print("=== Test 1A: CLI self-submission (no relayer) ===", flush=True)
        u_before = bal(args.rpc_url, str(keys["user_cli"].pubkey()))
        res_self, self_wall = run_cli([
            "transfer", "--store", str(wa), "--rpc", rpc_arg,
            "--self-submit", "--payer", str(priv / "user_cli.key"),
            "--to", pb["address"], "--amount", "50", "--expect-fee", "0",
            "--expiry-window", "900", "--keeper", keeper_arg,
        ] + A)
        u_after = bal(args.rpc_url, str(keys["user_cli"].pubkey()))
        assert res_self["self_submitted"] is True
        assert res_self["fee"] == 0
        verify_sig_self = res_self["verify_sig"]
        tx_self = fetch_tx_summary(args.rpc_url, verify_sig_self)
        open_sig_self = next(t["sig"] for t in res_self["txs"] if t["stage"] == "fund")
        close_sig_self = res_self["close_sig"]
        tx_open_self = fetch_tx_summary(args.rpc_url, open_sig_self)
        tx_close_self = fetch_tx_summary(args.rpc_url, close_sig_self)
        assert tx_self["fee_payer"] == str(keys["user_cli"].pubkey())
        assert tx_open_self["fee_payer"] == str(keys["user_cli"].pubkey())
        assert tx_close_self["fee_payer"] == str(keys["user_cli"].pubkey())
        scan_b1, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
        assert scan_b1["totals"] == [{"asset": 1, "value": "50"}], scan_b1["totals"]
        report["cli_self_submit"] = {
            "wall_s": self_wall,
            "proof_seconds": res_self["proof_seconds"],
            "fee_units": res_self["fee"],
            "user_lamports_before": u_before,
            "user_lamports_after": u_after,
            "user_net_lamports_spent": u_before - u_after,
            "upload_tx_count": sum(1 for t in res_self["txs"] if t["stage"] == "upload"),
            "open_tx": tx_open_self,
            "verify_tx": tx_self,
            "close_tx": tx_close_self,
            "recipient_balance_after": scan_b1["totals"],
        }
        print(f"CLI self-submit PASS: sig={verify_sig_self} cu={tx_self['cu']} fee_payer={tx_self['fee_payer']} net_spent={u_before - u_after} lamports", flush=True)

        # ------------------------------------------------------------------
        # 2. TWO INDEPENDENTLY STARTED RELAYERS WITH DIFFERENT FEE-PAYER KEYS
        # ------------------------------------------------------------------
        print("=== Test 2: Two independent relayers (different fee-payer keys & fees) ===", flush=True)
        relayer_results = []
        for idx, (port, fee, fkey, pkey, amt) in enumerate([
            (29611, 37, "relayer1_funding", "relayer1_payout", 40),
            (29612, 19, "relayer2_funding", "relayer2_payout", 40),
        ], start=1):
            rcfg = run / f"relayer-{idx}.json"
            rec_dir = run / f"recovery-{idx}"
            rcfg.write_text(json.dumps({
                "listen": f"127.0.0.1:{port}",
                "rpc_url": args.rpc_url,
                "allow_loopback_http": True,
                "funding_key_path": str(priv / f"{fkey}.key"),
                "pool": pool,
                "mint": NATIVE_MINT,
                "unit": 1_000_000,
                "registry_program": registry,
                "verifier": verifier,
                "upload_program": upload,
                "payout_account": str(keys[pkey].pubkey()),
                "fee_table": [[1, fee, fee]],
                "recovery_directory": str(rec_dir),
            }))
            rproc = subprocess.Popen(
                [str((args.bin_dir / "relayer_v2").resolve()), str(rcfg)],
                stdout=open(logs / f"relayer-{idx}.log", "w"),
                stderr=subprocess.STDOUT,
            )
            PROCS.append(rproc)
            fees_doc = wait_http(f"http://127.0.0.1:{port}/fees")
            assert fees_doc["payout_account"] == str(keys[pkey].pubkey())
            assert fees_doc["fee_table"] == [[1, fee, fee]]

            p_before = bal(args.rpc_url, str(keys[pkey].pubkey()))
            f_before = bal(args.rpc_url, str(keys[fkey].pubkey()))
            res_r, r_wall = run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg,
                "--relayer", f"http://127.0.0.1:{port}",
                "--to", pb["address"], "--amount", str(amt), "--expect-fee", str(fee),
                "--expiry-window", "900", "--keeper", keeper_arg,
            ] + A)
            # Wait briefly for relayer Stage 4 sweep to land
            time.sleep(2.5)
            p_after = bal(args.rpc_url, str(keys[pkey].pubkey()))
            f_after = bal(args.rpc_url, str(keys[fkey].pubkey()))
            assert p_after - p_before == fee * 1_000_000, f"payout delta mismatch: {p_after - p_before}"
            vsig = res_r["verify_sig"]
            tx_v = fetch_tx_summary(args.rpc_url, vsig)
            fsig = next((t["sig"] for t in (res_r.get("txs") or []) if t.get("stage") == "fund"), None)
            tx_f = fetch_tx_summary(args.rpc_url, fsig) if fsig else None
            relayer_results.append({
                "instance": idx,
                "url": f"http://127.0.0.1:{port}",
                "funding_pubkey": str(keys[fkey].pubkey()),
                "payout_pubkey": str(keys[pkey].pubkey()),
                "fee_units": fee,
                "payout_delta_lamports": p_after - p_before,
                "funding_net_delta_lamports": f_after - f_before,
                "wall_s": r_wall,
                "proof_seconds": res_r["proof_seconds"],
                "fund_tx": tx_f,
                "verify_tx": tx_v,
            })
            print(f"Relayer {idx} PASS: sig={vsig} cu={tx_v['cu']} ephem_payer={tx_v['fee_payer']} funding={keys[fkey].pubkey()} payout_delta=+{p_after - p_before}", flush=True)

        assert relayer_results[0]["funding_pubkey"] != relayer_results[1]["funding_pubkey"]
        assert relayer_results[0]["payout_pubkey"] != relayer_results[1]["payout_pubkey"]
        assert relayer_results[0]["verify_tx"]["fee_payer"] != relayer_results[1]["verify_tx"]["fee_payer"]
        scan_b2, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
        assert scan_b2["totals"] == [{"asset": 1, "value": "130"}], scan_b2["totals"]
        report["two_relayers"] = {"runs": relayer_results, "recipient_balance_after": scan_b2["totals"]}

        # ------------------------------------------------------------------
        # 4. KORA GENERIC PAYMASTER ON LIVE DEVNET
        # ------------------------------------------------------------------
        if args.kora_bin:
            print("=== Test 4: Kora generic paymaster on devnet ===", flush=True)
            kora_port = 29620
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
            signers_toml.write_text(f'''[signer_pool]
strategy = "round_robin"

[[signers]]
name = "kora_devnet_payer"
type = "memory"
private_key_env = "KORA_PRIVATE_KEY"
weight = 1
''')
            kora_env = os.environ.copy()
            kora_env["KORA_PRIVATE_KEY"] = (priv / "kora_payer.json").read_text().strip()
            kora_proc = subprocess.Popen(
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
            PROCS.append(kora_proc)
            kora_url = f"http://127.0.0.1:{kora_port}"
            ps = wait_kora(kora_url)
            assert ps["signer_address"] == str(keys["kora_payer"].pubkey()), ps
            print(f"Kora ready: signer={ps['signer_address']}", flush=True)

            k_before = bal(args.rpc_url, str(keys["kora_payer"].pubkey()))
            try:
                res_kora, kora_wall = run_cli([
                    "transfer", "--store", str(wa), "--rpc", rpc_arg,
                    "--kora", kora_url,
                    "--to", pb["address"], "--amount", "30", "--expect-fee", "0",
                    "--expiry-window", "900", "--keeper", keeper_arg,
                ] + A)
                k_after = bal(args.rpc_url, str(keys["kora_payer"].pubkey()))
                vsig_k = res_kora["verify_sig"]
                tx_vk = fetch_tx_summary(args.rpc_url, vsig_k)
                open_sig_k = next(t["sig"] for t in res_kora["txs"] if t["stage"] == "fund")
                close_sig_k = res_kora["close_sig"]
                tx_ok = fetch_tx_summary(args.rpc_url, open_sig_k)
                tx_ck = fetch_tx_summary(args.rpc_url, close_sig_k)
                assert tx_vk["fee_payer"] == str(keys["kora_payer"].pubkey())
                scan_b3, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
                assert scan_b3["totals"] == [{"asset": 1, "value": "160"}], scan_b3["totals"]
                report["kora_paymaster"] = {
                    "passed": True,
                    "signer_address": ps["signer_address"],
                    "wall_s": kora_wall,
                    "proof_seconds": res_kora["proof_seconds"],
                    "kora_lamports_before": k_before,
                    "kora_lamports_after": k_after,
                    "kora_net_lamports_spent": k_before - k_after,
                    "upload_tx_count": sum(1 for t in res_kora["txs"] if t["stage"] == "upload"),
                    "open_tx": tx_ok,
                    "verify_tx": tx_vk,
                    "close_tx": tx_ck,
                    "recipient_balance_after": scan_b3["totals"],
                }
                print(f"Kora PASS: sig={vsig_k} cu={tx_vk['cu']} fee_payer={tx_vk['fee_payer']} kora_net_spent={k_before - k_after} lamports", flush=True)
            except Exception as e:
                k_after = bal(args.rpc_url, str(keys["kora_payer"].pubkey()))
                report["kora_paymaster"] = {
                    "passed": False,
                    "signer_address": ps["signer_address"],
                    "error": str(e),
                    "kora_lamports_before": k_before,
                    "kora_lamports_after": k_after,
                }
                print(f"Kora BLOCKED/ERROR: {e}", flush=True)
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
        print(f"Done. Wrote {args.out_json}; payer net cost={start_payer_bal - end_payer_bal} lamports", flush=True)


if __name__ == "__main__":
    main()
