#!/usr/bin/env python3
"""Live Solana devnet CLI verification of Client R17 Automatic mode, public Kora gateway,
cheapest-relayer selection, withdrawal linkage checks, and destination-pays withdrawal.

Tests against deployed V2-PIN-9 SOL pool (zero on-chain change) and the public always-on
Kora + Aspis gateway at https://aspis.djbmaths.uk/relay/devnet:
  1. CLI Automatic transfer (no --relayer flag -> uses built-in https://aspis.djbmaths.uk/relay/devnet).
  2. CLI Automatic withdrawal to an empty (0 SOL) destination via https://aspis.djbmaths.uk/relay/devnet.
  3. CLI cheapest responsive relayer: given [dead, higher-fee local relayer_v2 (fee 25),
     public Kora (fee 10)], picks the cheaper public Kora gateway.
  4. CLI relayer-down transfer fallback: dead relayer + --payer -> automatic self-submit with
     one-line privacy notice.
  5. CLI relayer-down withdrawal guard: dead relayer + --payer -> refuses silent self-submit,
     prints the three options.
  6. CLI withdrawal linkage opt-in guard: --self-submit with depositing wallet without
     --allow-withdrawal-self-submit -> refused with linkage warning.
  7. CLI destination-pays withdrawal: unrelated funded destination B signs as fee payer via
     --destination-pays --payer <dest_B_key> --to <dest_B_pk>; zero linkage warning, depositing
     wallet A absent from all withdrawal transactions.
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

PUBLIC_DEVNET_RELAY = "https://aspis.djbmaths.uk/relay/devnet"
MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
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
    last_err: Exception | None = None
    for attempt in range(5):
        try:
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
        except Exception as e:
            last_err = e
            if attempt + 1 < 5:
                time.sleep(1.0 + attempt)
    raise RuntimeError(f"send_sol failed after retries: {last_err}")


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
                "cu": meta["computeUnitsConsumed"],
                "fee_lamports": meta["fee"],
                "fee_payer": keys[0],
                "signers": keys[:n_sig],
                "account_count": len(keys),
            }
        time.sleep(0.4)
    raise RuntimeError(f"getTransaction missing for {sig}")


def wait_http(url: str, tries: int = 80) -> dict:
    for _ in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "aspis-v2-client/1.0"})
            with urllib.request.urlopen(req, timeout=5) as r:
                return json.load(r)
        except Exception:
            time.sleep(0.3)
    raise RuntimeError(f"service did not start: {url}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--work-dir", type=pathlib.Path, required=True)
    ap.add_argument("--bin-dir", type=pathlib.Path, required=True)
    ap.add_argument("--ids-json", type=pathlib.Path, required=True)
    ap.add_argument("--payer-key", type=pathlib.Path, required=True)
    ap.add_argument("--rpc-url-file", type=pathlib.Path, required=True)
    ap.add_argument("--service-rpc-url", default=None, help="Optional loopback RPC forwarder URL for relayer_v2/keeper_v2")
    ap.add_argument("--public-relay", default=PUBLIC_DEVNET_RELAY)
    ap.add_argument("--out-json", type=pathlib.Path, required=True)
    args = ap.parse_args()

    work = args.work_dir.resolve()
    work.mkdir(mode=0o700, parents=True, exist_ok=True)
    logs = work / "logs"
    logs.mkdir(mode=0o700, exist_ok=True)
    ids = json.loads(args.ids_json.read_text())
    rpc_url = args.rpc_url_file.read_text().strip()
    genesis = rpc(rpc_url, "getGenesisHash")
    assert genesis == ids["genesis"] and genesis != MAINNET_GENESIS, f"wrong genesis: {genesis}"

    main_payer = Keypair.from_bytes(bytes(json.loads(args.payer_key.read_text())))
    cli_bin = args.bin_dir / "cli_wallet_v2"
    relayer_bin = args.bin_dir / "relayer_v2"
    keeper_bin = args.bin_dir / "keeper_v2"

    pub_fees = wait_http(f"{args.public_relay.rstrip('/')}/fees", tries=20)
    assert pub_fees.get("protocol") == "kora" and pub_fees.get("kora_signer"), pub_fees
    kora_payout = pub_fees["payout_account"]

    keys_dir = work / "keys"
    keys_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
    temp_keys: dict[str, Keypair] = {}
    key_paths: dict[str, pathlib.Path] = {}
    for name in ("user_a", "empty_dest", "dest_pays_b", "exp_rel_fund", "exp_rel_payout", "keeper"):
        seed = os.urandom(32)
        p = keys_dir / f"{name}.key"
        write_secret(p, seed)
        temp_keys[name] = Keypair.from_seed(seed)
        key_paths[name] = p

    pass_a = keys_dir / "pass_a.txt"
    pass_b = keys_dir / "pass_b.txt"
    write_secret(pass_a, b"r17-auto-devnet-pass-a\n")
    write_secret(pass_b, b"r17-auto-devnet-pass-b\n")

    def run_cli(cmd_args: list[str], allow_fail: bool = False) -> tuple[int, dict | None, str, str]:
        p = subprocess.run([str(cli_bin), *cmd_args], capture_output=True, text=True, timeout=600)
        if not allow_fail and p.returncode != 0:
            raise RuntimeError(f"cli_wallet_v2 {cmd_args[0]} failed ({p.returncode}):\nSTDOUT: {p.stdout}\nSTDERR: {p.stderr}")
        parsed = None
        if p.stdout.strip():
            try:
                parsed = json.loads(p.stdout)
            except Exception:
                pass
        return p.returncode, parsed, p.stdout, p.stderr

    def init_wallet(store: pathlib.Path, extra: list[str]) -> dict:
        if store.exists():
            shutil.rmtree(store)
        phrase = pathlib.Path(str(store) + ".phrase")
        phrase.unlink(missing_ok=True)
        p = subprocess.Popen(
            [str(cli_bin), "init", "--store", str(store), "--phrase-out-file", str(phrase), *extra],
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

    evidence: dict = {
        "genesis": genesis,
        "pool": ids["pool"],
        "public_relay": args.public_relay,
        "public_relay_fees": pub_fees,
    }

    try:
        print("Funding temporary devnet wallets...", flush=True)
        send_sol(rpc_url, main_payer, temp_keys["user_a"].pubkey(), 750_000_000)
        send_sol(rpc_url, main_payer, temp_keys["dest_pays_b"].pubkey(), 600_000_000)
        send_sol(rpc_url, main_payer, temp_keys["exp_rel_fund"].pubkey(), 450_000_000)
        send_sol(rpc_url, main_payer, temp_keys["exp_rel_payout"].pubkey(), 2_000_000)
        send_sol(rpc_url, main_payer, temp_keys["keeper"].pubkey(), 100_000_000)
        assert bal(rpc_url, str(temp_keys["empty_dest"].pubkey())) == 0

        # Keeper config passed to CLI via --keeper
        svc_rpc = args.service_rpc_url or rpc_url
        keeper_cfg = work / "keeper.json"
        keeper_cfg.write_text(json.dumps({
            "rpc_url": svc_rpc,
            "allow_loopback_http": True,
            "pool": ids["pool"],
            "mint": NATIVE_MINT,
            "payer_key_path": str(key_paths["keeper"]),
            "journal_path": str(work / "keeper-journal.json"),
            "expected_genesis": genesis,
            "cu_limit": 1_299_999,
            "cu_price_micro_lamports": 0,
            "confirm_timeout_ms": 180_000,
        }))
        keeper_arg = f"{keeper_bin.resolve()}:{keeper_cfg}"

        def ensure_checkpoint() -> None:
            for attempt in range(8):
                p = subprocess.run(
                    [str(keeper_bin.resolve()), "once", str(keeper_cfg)],
                    capture_output=True,
                    text=True,
                )
                if p.returncode == 0:
                    return
                if attempt + 1 < 8:
                    time.sleep(1.0)
            raise RuntimeError(f"keeper_v2 once failed after retries: {p.stdout} {p.stderr}")

        # Higher-fee local relayer_v2 (fee = 25) to prove Automatic picks cheaper public Kora (fee = 10)
        exp_rec = work / "exp_rec"
        exp_rec.mkdir(exist_ok=True)
        exp_cfg = work / "exp_relayer.json"
        exp_cfg.write_text(json.dumps({
            "listen": "127.0.0.1:29781",
            "rpc_url": svc_rpc,
            "allow_loopback_http": True,
            "funding_key_path": str(key_paths["exp_rel_fund"]),
            "payout_account": str(temp_keys["exp_rel_payout"].pubkey()),
            "pool": ids["pool"],
            "mint": NATIVE_MINT,
            "unit": 1_000_000,
            "registry_program": ids["registry"],
            "verifier": ids["verifier"],
            "upload_program": ids["upload"],
            "registry_version": "auto",
            "cors_allow_origin": "*",
            "fee_table": [[1, 25, 25]],
            "recovery_directory": str(exp_rec),
        }))
        rel_proc = subprocess.Popen(
            [str(relayer_bin), str(exp_cfg)],
            stdout=open(logs / "exp_relayer.log", "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(rel_proc)
        wait_http("http://127.0.0.1:29781/fees")

        store_a = work / "store_a"
        store_b = work / "store_b"
        common = [
            "--pool", ids["pool"],
            "--mint", NATIVE_MINT,
            "--registry", ids["registry"],
            "--verifier", ids["verifier"],
            "--upload", ids["upload"],
            "--asset-id", "1",
            "--unit", "1000000",
            "--expected-genesis", genesis,
            "--domain-hex", ids["domain_hex"],
        ]
        A = ["--passphrase-file", str(pass_a)]
        B = ["--passphrase-file", str(pass_b)]
        rpc_arg = f"@{args.rpc_url_file}"

        init_wallet(store_a, common + ["--mode", "random"] + A)
        ib = init_wallet(store_b, common + ["--mode", "random"] + B)
        addr_b = ib["address"]

        # Verify built-in devnet default list is populated automatically
        _, rl_def, _, _ = run_cli(["relayers", "--store", str(store_a)] + A)
        assert rl_def["relayers"] == [PUBLIC_DEVNET_RELAY] and rl_def["custom"] is False, rl_def
        evidence["default_relayers"] = rl_def

        # Deposit 0.300 SOL from user_a (also records user_a in deposit_payers!)
        print("Depositing 0.300 SOL from user_a...", flush=True)
        _, dep_res, _, _ = run_cli([
            "deposit", "--store", str(store_a), "--rpc", rpc_arg,
            "--payer", str(key_paths["user_a"]), "--amount", "300", "--lane", "0",
        ] + A)
        evidence["deposit"] = dep_res
        ensure_checkpoint()

        # 1. CLI Automatic transfer (NO --relayer flag -> uses built-in public Kora gateway!)
        print("1. CLI Automatic transfer via public https://aspis.djbmaths.uk/relay/devnet...", flush=True)
        kora_before_1 = bal(rpc_url, kora_payout)
        t0 = time.monotonic()
        _, tr1, _, _ = run_cli([
            "transfer", "--store", str(store_a), "--rpc", rpc_arg,
            "--to", addr_b, "--amount", "40", "--expiry-window", "900", "--keeper", keeper_arg,
        ] + A)
        wall_1 = round(time.monotonic() - t0, 3)
        kora_after_1 = bal(rpc_url, kora_payout)
        tx1 = fetch_tx_summary(rpc_url, tr1["verify_sig"])
        assert tr1["kora_submitted"] is True and tr1["relayer_used"] == args.public_relay, tr1
        assert tx1["err"] is None and tx1["cu"] < 1_300_000, tx1
        assert kora_after_1 > kora_before_1, f"kora payout did not increase: {kora_before_1} -> {kora_after_1}"
        evidence["auto_transfer_public_kora"] = {
            "wall_s": wall_1,
            "kora_submitted": tr1["kora_submitted"],
            "relayer_used": tr1["relayer_used"],
            "kora_payout_delta": kora_after_1 - kora_before_1,
            "verify_tx": tx1,
            "close_sig": tr1.get("close_sig"),
            "proof_seconds": tr1.get("proof_seconds"),
        }
        print(f"   PASS transfer CU={tx1['cu']} sig={tx1['signature']} kora_delta=+{kora_after_1 - kora_before_1}", flush=True)
        ensure_checkpoint()

        # 2. CLI Automatic withdrawal to an EMPTY (0 SOL) destination via public Kora gateway!
        print("2. CLI Automatic withdrawal to empty destination via public Kora gateway...", flush=True)
        dest_before = bal(rpc_url, str(temp_keys["empty_dest"].pubkey()))
        assert dest_before == 0
        t0 = time.monotonic()
        _, wd1, _, _ = run_cli([
            "withdraw", "--store", str(store_a), "--rpc", rpc_arg,
            "--to", str(temp_keys["empty_dest"].pubkey()), "--amount", "30",
            "--expiry-window", "900", "--keeper", keeper_arg,
        ] + A)
        wall_2 = round(time.monotonic() - t0, 3)
        dest_after = bal(rpc_url, str(temp_keys["empty_dest"].pubkey()))
        tx2 = fetch_tx_summary(rpc_url, wd1["verify_sig"])
        assert wd1["kora_submitted"] is True and wd1["relayer_used"] == args.public_relay, wd1
        assert tx2["err"] is None and tx2["cu"] < 1_300_000, tx2
        assert dest_after == 30_000_000, f"empty dest expected 30_000_000 got {dest_after}"
        evidence["auto_withdrawal_public_kora"] = {
            "wall_s": wall_2,
            "destination": str(temp_keys["empty_dest"].pubkey()),
            "dest_before_lamports": dest_before,
            "dest_after_lamports": dest_after,
            "relayer_used": wd1["relayer_used"],
            "verify_tx": tx2,
            "close_sig": wd1.get("close_sig"),
        }
        print(f"   PASS withdrawal CU={tx2['cu']} sig={tx2['signature']} dest=0->30,000,000", flush=True)
        ensure_checkpoint()

        # 3. Cheapest responsive relayer selection: [dead, expensive local relayer (fee 25), public Kora (fee 10)]
        print("3. CLI cheapest responsive relayer selection...", flush=True)
        t0 = time.monotonic()
        _, tr_cheap, _, _ = run_cli([
            "transfer", "--store", str(store_a), "--rpc", rpc_arg,
            "--relayer", "http://127.0.0.1:29699",
            "--relayer", "http://127.0.0.1:29781",
            "--relayer", args.public_relay,
            "--to", addr_b, "--amount", "20", "--expiry-window", "900", "--keeper", keeper_arg,
        ] + A)
        wall_3 = round(time.monotonic() - t0, 3)
        tx3 = fetch_tx_summary(rpc_url, tr_cheap["verify_sig"])
        assert tr_cheap["relayer_used"] == args.public_relay and tr_cheap["kora_submitted"] is True, tr_cheap
        assert tx3["err"] is None and tx3["cu"] < 1_300_000, tx3
        evidence["cheapest_relayer_selection"] = {
            "wall_s": wall_3,
            "candidates": ["http://127.0.0.1:29699", "http://127.0.0.1:29781", args.public_relay],
            "relayer_used": tr_cheap["relayer_used"],
            "relayers_tried": tr_cheap["relayers_tried"],
            "verify_tx": tx3,
        }
        print(f"   PASS cheapest picked {tr_cheap['relayer_used']} CU={tx3['cu']}", flush=True)
        ensure_checkpoint()

        # 4. Relayer-down transfer fallback -> self-submit automatically with privacy notice
        print("4. CLI all relayers down -> Automatic transfer fallback to self-submit...", flush=True)
        t0 = time.monotonic()
        _, tr_fb, _, tr_fb_err = run_cli([
            "transfer", "--store", str(store_a), "--rpc", rpc_arg,
            "--relayer", "http://127.0.0.1:29699",
            "--payer", str(key_paths["user_a"]),
            "--to", addr_b, "--amount", "20", "--expiry-window", "900", "--keeper", keeper_arg,
        ] + A)
        wall_4 = round(time.monotonic() - t0, 3)
        tx4 = fetch_tx_summary(rpc_url, tr_fb["verify_sig"])
        assert tr_fb["self_submitted"] is True and tr_fb["fallback_to_self_submit"] is True, tr_fb
        assert "paying address is visible on chain" in tr_fb_err, tr_fb_err
        assert tx4["err"] is None and tx4["cu"] < 1_300_000, tx4
        evidence["relayer_down_transfer_fallback"] = {
            "wall_s": wall_4,
            "fallback_to_self_submit": tr_fb["fallback_to_self_submit"],
            "stderr_note": tr_fb_err.strip(),
            "verify_tx": tx4,
        }
        print(f"   PASS transfer fallback CU={tx4['cu']} sig={tx4['signature']}", flush=True)
        ensure_checkpoint()

        # 5. Relayer-down withdrawal guard: NEVER self-submits silently
        print("5. CLI all relayers down -> Automatic withdrawal refuses silent self-submit...", flush=True)
        rc5, _, _, err5 = run_cli([
            "withdraw", "--store", str(store_a), "--rpc", rpc_arg,
            "--relayer", "http://127.0.0.1:29699",
            "--payer", str(key_paths["user_a"]),
            "--to", str(temp_keys["dest_pays_b"].pubkey()), "--amount", "20", "--keeper", keeper_arg,
        ] + A, allow_fail=True)
        assert rc5 != 0 and "never self-submitting silently" in err5 and "--destination-pays" in err5, (rc5, err5)
        evidence["relayer_down_withdrawal_refused"] = {"exit_code": rc5, "stderr": err5.strip()}
        print("   PASS withdrawal silent self-submit refused", flush=True)

        # 6. Explicit --self-submit on withdrawal with depositing wallet A without --allow-withdrawal-self-submit -> refused
        print("6. CLI withdrawal linkage warning guard...", flush=True)
        rc6, _, _, err6 = run_cli([
            "withdraw", "--store", str(store_a), "--rpc", rpc_arg,
            "--self-submit", "--payer", str(key_paths["user_a"]),
            "--to", str(temp_keys["dest_pays_b"].pubkey()), "--amount", "20", "--keeper", keeper_arg,
        ] + A, allow_fail=True)
        assert rc6 != 0 and "publicly linked to the address you withdraw to" in err6, (rc6, err6)
        evidence["withdrawal_linkage_guard_refused"] = {"exit_code": rc6, "stderr": err6.strip()}
        print("   PASS withdrawal linkage guard refused without opt-in", flush=True)

        # 7. Destination pays its own fee withdrawal on live devnet!
        print("7. CLI destination-pays withdrawal (--destination-pays --payer dest_B)...", flush=True)
        b_before = bal(rpc_url, str(temp_keys["dest_pays_b"].pubkey()))
        t0 = time.monotonic()
        _, wd_dest, _, wd_dest_err = run_cli([
            "withdraw", "--store", str(store_a), "--rpc", rpc_arg,
            "--destination-pays", "--payer", str(key_paths["dest_pays_b"]),
            "--to", str(temp_keys["dest_pays_b"].pubkey()), "--amount", "25",
            "--expiry-window", "900", "--keeper", keeper_arg,
        ] + A)
        wall_7 = round(time.monotonic() - t0, 3)
        b_after = bal(rpc_url, str(temp_keys["dest_pays_b"].pubkey()))
        tx7 = fetch_tx_summary(rpc_url, wd_dest["verify_sig"])
        fund_sig7 = wd_dest.get("session_fund_sig")
        fund_tx7 = fetch_tx_summary(rpc_url, fund_sig7) if fund_sig7 else None
        assert wd_dest["self_submitted"] is True and wd_dest["destination_pays"] is True, wd_dest
        assert wd_dest["withdrawal_linkage_warning"] is False, wd_dest
        assert tx7["err"] is None and tx7["cu"] < 1_300_000, tx7
        if fund_tx7 is not None:
            assert fund_tx7["fee_payer"] == str(temp_keys["dest_pays_b"].pubkey()), fund_tx7
            assert str(temp_keys["user_a"].pubkey()) not in fund_tx7["signers"], "depositor wallet A leaked into session fund!"
        else:
            assert tx7["fee_payer"] == str(temp_keys["dest_pays_b"].pubkey()), tx7
        assert str(temp_keys["user_a"].pubkey()) not in tx7["signers"], "depositor wallet A leaked into destination-pays withdrawal!"
        net_delta = b_after - b_before
        assert 25_000_000 - 2_000_000 <= net_delta <= 25_000_000 - 500_000, f"unexpected dest_pays delta {net_delta}"
        evidence["destination_pays_withdrawal"] = {
            "wall_s": wall_7,
            "destination": str(temp_keys["dest_pays_b"].pubkey()),
            "depositor_wallet": str(temp_keys["user_a"].pubkey()),
            "depositor_absent_from_signers": (
                str(temp_keys["user_a"].pubkey()) not in tx7["signers"]
                and (fund_tx7 is None or str(temp_keys["user_a"].pubkey()) not in fund_tx7["signers"])
            ),
            "linkage_warning": wd_dest["withdrawal_linkage_warning"],
            "stderr_note": wd_dest_err.strip(),
            "dest_net_delta_lamports": net_delta,
            "session_fund_tx": fund_tx7,
            "verify_tx": tx7,
            "close_sig": wd_dest.get("close_sig"),
            "session_sweep_sig": wd_dest.get("session_sweep_sig"),
        }
        print(f"   PASS destination-pays withdrawal CU={tx7['cu']} sig={tx7['signature']} delta={net_delta}", flush=True)

        # Scan Wallet B to verify all three transfers (40 + 20 + 20 = 80 units) arrived
        _, bal_b, _, _ = run_cli(["scan", "--store", str(store_b), "--rpc", rpc_arg] + B)
        assert int(bal_b["totals"][0]["value"]) == 80, bal_b
        evidence["recipient_b_balance"] = bal_b["totals"]

    finally:
        cleanup()
        time.sleep(1)
        evidence["swept_lamports"] = sweep_all(rpc_url, temp_keys, main_payer.pubkey())
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(evidence, indent=2) + "\n")
        print(f"Wrote {args.out_json}", flush=True)


if __name__ == "__main__":
    main()
