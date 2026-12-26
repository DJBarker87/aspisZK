#!/usr/bin/env python3
"""End-to-end runner for Aspis V2-PIN-5 on local Agave 4.4.2 and Solana devnet.

Deploys all four sBPFv3 programs UPGRADEABLE with --max-len equal to the exact
ELF byte length (never running Registry FreezeV2 and never making any program
immutable), initialises native SOL and legacy SPL width-24 pools (AS2I),
registers and freezes Registry V1 PDAs (Initialize -> ScheduleProfile ->
Activate -> Freeze), runs the full 8-payment matrix (SOL/SPL x transfer/
withdrawal x fee 0/37) with each payment staged via aspis-upload and settled
in ONE TxV1 transaction within 1,299,999 CU, executes 12 on-chain negative
cases (8 replays + 2 wrong-destination + 2 altered-proof) with skipPreflight,
runs ops/authorities.py --registry-v1 snapshot + verification against both
pools, and runs ops/recover.py (without --close-programs) so all staging,
vcheck, throwaway SOL, and test SPL accounts are cleaned up while programs,
pools, and vaults remain deployed for public inspection.

Safety:
  - Refuses mainnet genesis unconditionally.
  - Refuses non-loopback RPC URLs and devnet genesis unless --allow-devnet.
  - Never prints, logs, or commits private key material.
"""
from __future__ import annotations

import argparse
import base64
import concurrent.futures
import hashlib
import json
import os
import secrets
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
DOMAIN_HEX = "55" * 32
SETTLE_CU_LIMIT = 1_299_999
UPLOAD_HEADER_PLUS_PROOF_STAGING_BYTES = 848 + 65_372  # 66,220 bytes
VCHECK_BYTES = 1768
TOKEN_DECIMALS = 6
UNIT = 10**TOKEN_DECIMALS  # 1,000,000 lamports (SOL) or raw token units (SPL)


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


class RpcClient:
    def __init__(self, url: str, max_retries: int = 8, min_interval: float = 0.0) -> None:
        self.url = url
        self.max_retries = max_retries
        self.min_interval = min_interval
        self._last_call = 0.0

    def call(self, method: str, params: list[Any] | None = None, timeout: int = 60) -> Any:
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
        last_err: Exception | None = None
        for attempt in range(self.max_retries):
            if self.min_interval > 0:
                gap = self.min_interval - (time.monotonic() - self._last_call)
                if gap > 0:
                    time.sleep(gap)
            self._last_call = time.monotonic()
            req = urllib.request.Request(self.url, data=body, headers={"Content-Type": "application/json"})
            try:
                with urllib.request.urlopen(req, timeout=timeout) as resp:
                    payload = json.load(resp)
            except urllib.error.HTTPError as e:
                last_err = e
                if e.code in (429, 500, 502, 503, 504):
                    wait = min(30.0, 1.5 * (2**attempt))
                    log(f"RPC {method} HTTP {e.code} (attempt {attempt + 1}/{self.max_retries}); backing off {wait:.1f}s")
                    time.sleep(wait)
                    continue
                raise
            except (urllib.error.URLError, TimeoutError, ConnectionResetError, OSError) as e:
                last_err = e
                wait = min(30.0, 1.5 * (2**attempt))
                log(f"RPC {method} transport error {e} (attempt {attempt + 1}/{self.max_retries}); backing off {wait:.1f}s")
                time.sleep(wait)
                continue
            if payload.get("error") is not None:
                err = payload["error"]
                code = err.get("code") if isinstance(err, dict) else None
                msg = str(err)
                # Retry transient rate-limit / blockhash-not-found / node-behind RPC errors
                if code in (429, -32005, -32004) or "Too Many Requests" in msg or "rate" in msg.lower():
                    wait = min(30.0, 1.5 * (2**attempt))
                    log(f"RPC {method} error {err} (attempt {attempt + 1}/{self.max_retries}); backing off {wait:.1f}s")
                    time.sleep(wait)
                    last_err = RuntimeError(f"RPC {method} error: {err}")
                    continue
                raise RuntimeError(f"RPC {method} error: {err}")
            return payload["result"]
        raise RuntimeError(f"RPC {method} exhausted retries: {last_err}")

    def get_genesis_hash(self) -> str:
        return self.call("getGenesisHash")

    def get_version(self) -> dict[str, Any]:
        return self.call("getVersion")

    def get_slot(self, commitment: str = "confirmed") -> int:
        return int(self.call("getSlot", [{"commitment": commitment}]))

    def get_balance(self, pubkey: str, commitment: str = "confirmed") -> int:
        return int(self.call("getBalance", [pubkey, {"commitment": commitment}])["value"])

    def get_rent_min(self, space: int) -> int:
        return int(self.call("getMinimumBalanceForRentExemption", [space]))

    def get_latest_blockhash(self, commitment: str = "confirmed") -> str:
        return self.call("getLatestBlockhash", [{"commitment": commitment}])["value"]["blockhash"]

    def get_account_info(self, pubkey: str, commitment: str = "confirmed") -> dict[str, Any] | None:
        return self.call("getAccountInfo", [pubkey, {"encoding": "base64", "commitment": commitment}])["value"]

    def get_account_bytes(self, pubkey: str, commitment: str = "confirmed") -> bytes | None:
        info = self.get_account_info(pubkey, commitment=commitment)
        if info is None:
            return None
        return base64.b64decode(info["data"][0], validate=True)

    def get_token_balance(self, pubkey: str, commitment: str = "confirmed") -> int:
        data = self.get_account_bytes(pubkey, commitment=commitment)
        if data is None or len(data) < 72:
            raise RuntimeError(f"token account {pubkey} missing or short")
        return int.from_bytes(data[64:72], "little")

    def send_raw_tx(self, wire: bytes, skip_preflight: bool = False) -> str:
        b64 = base64.b64encode(wire).decode("ascii")
        opts = {
            "encoding": "base64",
            "skipPreflight": skip_preflight,
            "preflightCommitment": "confirmed",
            "maxRetries": 5,
        }
        return self.call("sendTransaction", [b64, opts])

    def confirm_and_fetch(self, sig: str, timeout: float = 120.0) -> dict[str, Any]:
        deadline = time.monotonic() + timeout
        poll_sleep = 0.25 if self.min_interval == 0 else max(0.8, self.min_interval)
        while time.monotonic() < deadline:
            st = self.call("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
            if st is not None and st.get("confirmationStatus") in ("confirmed", "finalized"):
                tx = self.call(
                    "getTransaction",
                    [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}],
                )
                if tx is not None:
                    return tx
            time.sleep(poll_sleep)
        raise TimeoutError(f"timeout waiting for confirmation of {sig}")


def run_cmd(cmd: list[str], check: bool = True, retries: int = 1, retry_sleep: float = 5.0) -> subprocess.CompletedProcess[str]:
    for attempt in range(retries):
        proc = subprocess.run(cmd, text=True, capture_output=True)
        if proc.returncode == 0 or not check:
            return proc
        if attempt + 1 < retries:
            log(f"Command failed (attempt {attempt + 1}/{retries}); retrying in {retry_sleep:.0f}s: {proc.stderr.strip()[:200]}")
            time.sleep(retry_sleep)
        else:
            raise RuntimeError(
                f"command failed ({proc.returncode}): {' '.join(cmd)}\n"
                f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
            )
    raise RuntimeError("unreachable")


def call_helper(helper_bin: Path, payload: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run([str(helper_bin)], input=json.dumps(payload), text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(f"v2_devnet5_helper failed: {proc.stderr}")
    return json.loads(proc.stdout)


def save_json_atomic(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    os.replace(tmp, path)


def gen_keypair(keygen_bin: str, path: Path) -> str:
    if not path.exists():
        run_cmd([keygen_bin, "new", "--no-bip39-passphrase", "--silent", "-o", str(path)])
        os.chmod(path, 0o600)
    return run_cmd([keygen_bin, "pubkey", str(path)]).stdout.strip()


def wait_for_slot(rpc: RpcClient, target_slot: int, poll_s: float = 0.6) -> None:
    while rpc.get_slot("confirmed") < target_slot:
        time.sleep(poll_s)


def send_tx_v1(
    rpc: RpcClient,
    helper_bin: Path,
    signers: list[Path],
    ixs: list[dict[str, Any]],
    cu_limit: int = 400_000,
    expect_fail: bool = False,
    tx_retries: int = 4,
    simulate_first: bool = False,
) -> dict[str, Any]:
    last_err: Exception | None = None
    for attempt in range(tx_retries):
        bh = rpc.get_latest_blockhash("confirmed")
        signed = call_helper(
            helper_bin,
            {
                "action": "sign_tx_v1",
                "keypair_paths": [str(p) for p in signers],
                "instructions": ixs,
                "blockhash": bh,
                "cu_limit": cu_limit,
            },
        )
        wire = bytes.fromhex(signed["wire_hex"])
        sim = None
        if simulate_first:
            # EDGENET2: Edgenet transaction metadata carries no logs and no returnData, so the
            # transaction is simulated once, immediately before it is sent, to read its return data.
            sim_res = rpc.call("simulateTransaction", [
                base64.b64encode(wire).decode("ascii"),
                {"encoding": "base64", "sigVerify": False, "commitment": "confirmed"},
            ])["value"]
            sim_rd = (sim_res.get("returnData") or {}).get("data")
            sim = {
                "err": sim_res.get("err"),
                "units_consumed": sim_res.get("unitsConsumed"),
                "return_data": base64.b64decode(sim_rd[0], validate=True) if sim_rd else b"",
                "log_lines": len(sim_res.get("logs") or []),
            }
        try:
            sig = rpc.send_raw_tx(wire, skip_preflight=expect_fail)
            tx = rpc.confirm_and_fetch(sig)
        except Exception as e:
            last_err = e
            if attempt + 1 < tx_retries:
                wait = min(20.0, 2.0 * (2**attempt))
                log(f"send_tx_v1 retry {attempt + 1}/{tx_retries} after error: {str(e)[:180]}")
                time.sleep(wait)
                continue
            raise
        meta = tx.get("meta") or {}
        err = meta.get("err")
        cu = int(meta.get("computeUnitsConsumed", 0))
        fee = int(meta.get("fee", 0))
        slot = int(tx.get("slot", 0))
        logs = meta.get("logMessages") or []
        ret_data = b""
        rd = meta.get("returnData")
        if rd and rd.get("data"):
            ret_data = base64.b64decode(rd["data"][0], validate=True)
        if expect_fail:
            if err is None:
                raise AssertionError(f"Expected tx failure but succeeded: {sig}")
            return {
                "signature": sig,
                "slot": slot,
                "err": err,
                "cu_consumed": cu,
                "fee_lamports": fee,
                "wire_bytes": len(wire),
                "logs": logs,
            }
        if err is not None:
            raise RuntimeError(f"Transaction failed ({sig}): err={err}\nlogs={logs}")
        return {
            "signature": sig,
            "slot": slot,
            "err": None,
            "cu_consumed": cu,
            "fee_lamports": fee,
            "wire_bytes": len(wire),
            "return_data": ret_data,
            "logs": logs,
            "simulation": sim,
        }
    raise RuntimeError(f"send_tx_v1 failed: {last_err}")


def snapshot_accounts(rpc: RpcClient, addrs: dict[str, str]) -> dict[str, str]:
    out: dict[str, str] = {}
    for label, pk in addrs.items():
        info = rpc.get_account_info(pk, commitment="confirmed")
        if info is None:
            out[label] = "MISSING"
        else:
            raw = base64.b64decode(info["data"][0], validate=True)
            out[label] = f"{info['lamports']}:{info['owner']}:{hashlib.sha256(raw).hexdigest()}"
    return out


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Aspis V2-PIN-5 devnet / local validator runner")
    ap.add_argument("--rpc-url", required=True)
    ap.add_argument("--allow-devnet", action="store_true")
    ap.add_argument("--agave-bin", required=True, type=Path)
    ap.add_argument("--helper-bin", required=True, type=Path)
    ap.add_argument("--pool-so", required=True, type=Path)
    ap.add_argument("--verifier-so", required=True, type=Path)
    ap.add_argument("--registry-so", required=True, type=Path)
    ap.add_argument("--upload-so", required=True, type=Path)
    ap.add_argument("--pool-keypair", required=True, type=Path)
    ap.add_argument("--verifier-keypair", required=True, type=Path)
    ap.add_argument("--registry-keypair", required=True, type=Path)
    ap.add_argument("--upload-keypair", required=True, type=Path)
    ap.add_argument("--registry-governance-keypair", required=True, type=Path)
    ap.add_argument("--payer-keypair", required=True, type=Path)
    ap.add_argument("--out-dir", required=True, type=Path)
    ap.add_argument("--airdrop-sol", type=float, default=0.0)
    ap.add_argument("--upload-concurrency", type=int, default=1)
    ap.add_argument("--rpc-min-interval", type=float, default=0.0)
    ap.add_argument("--write-retries", type=int, default=10)
    ap.add_argument("--with-cu-price", type=int, default=None)
    ap.add_argument("--litesvm-matrix-json", type=Path, default=None)
    ap.add_argument("--skip-deploy", action="store_true")
    ap.add_argument("--resume-existing-assets", action="store_true")
    # EDGENET2: continue on an existing deployment whose AS2I, Registry V1, deposits and
    # checkpoint 0 are already on chain (run1 stopped at the first settlement).  Skips those
    # sends, recomputes the deterministic notes offline and reads checkpoint 0 from the chain.
    ap.add_argument("--resume-after-checkpoint", action="store_true")
    ap.add_argument("--stage-tag-prefix", default="d5")
    # EDGENET2: a settlement that landed in an earlier invocation (CASE=SIGNATURE).  The case is
    # not re-staged or re-settled; its transaction is fetched from the chain.  Edgenet's RPC
    # returns neither logs nor returnData in transaction metadata, so its return-data hash is
    # not available for such a case.
    ap.add_argument("--adopt-settled", action="append", default=[], metavar="CASE=SIGNATURE")
    return ap.parse_args()


def main() -> None:
    args = parse_args()
    parsed = urllib.parse.urlparse(args.rpc_url)
    is_loopback = parsed.hostname in ("127.0.0.1", "localhost", "::1")
    if not is_loopback and not args.allow_devnet:
        raise SystemExit(f"REFUSING non-loopback RPC {parsed.hostname!r} without --allow-devnet")

    rpc = RpcClient(args.rpc_url, min_interval=args.rpc_min_interval)
    genesis = rpc.get_genesis_hash()
    if genesis == MAINNET_GENESIS:
        raise SystemExit("REFUSING mainnet unconditionally")
    if genesis == DEVNET_GENESIS and not args.allow_devnet:
        raise SystemExit("REFUSING devnet without --allow-devnet")
    version_info = rpc.get_version()
    log(f"Connected to RPC (cluster={version_info.get('solana-core')}, genesis={genesis})")

    ops_dir = Path(__file__).resolve().parent.parent / "ops"
    solana_bin = str(args.agave_bin / "solana")
    keygen_bin = str(args.agave_bin / "solana-keygen")
    spl_bin = str(args.agave_bin / "spl-token")

    out_dir = args.out_dir.resolve()
    keys_dir = out_dir / "keys"
    buf_dir = out_dir / "buffers"
    cache_dir = out_dir / "proof-cache"
    keys_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(keys_dir, 0o700)
    buf_dir.mkdir(parents=True, exist_ok=True)
    cache_dir.mkdir(parents=True, exist_ok=True)

    ledger_path = out_dir / "rent_ledger.json"
    manifest_path = out_dir / "deploy_manifest.json"
    hashes_path = out_dir / "expected_hashes.json"

    payer_kp = args.payer_keypair.resolve()
    reg_auth_kp = args.registry_governance_keypair.resolve()
    pool_kp = args.pool_keypair.resolve()
    verifier_kp = args.verifier_keypair.resolve()
    registry_kp = args.registry_keypair.resolve()
    upload_kp = args.upload_keypair.resolve()

    payer_pk = run_cmd([keygen_bin, "pubkey", str(payer_kp)]).stdout.strip()
    reg_auth_pk = run_cmd([keygen_bin, "pubkey", str(reg_auth_kp)]).stdout.strip()
    pool_pk = run_cmd([keygen_bin, "pubkey", str(pool_kp)]).stdout.strip()
    verifier_pk = run_cmd([keygen_bin, "pubkey", str(verifier_kp)]).stdout.strip()
    registry_pk = run_cmd([keygen_bin, "pubkey", str(registry_kp)]).stdout.strip()
    upload_pk = run_cmd([keygen_bin, "pubkey", str(upload_kp)]).stdout.strip()

    if args.airdrop_sol > 0:
        if not is_loopback:
            raise SystemExit("REFUSING --airdrop-sol on non-loopback cluster")
        log(f"Airdropping {args.airdrop_sol} SOL to local payer {payer_pk}")
        run_cmd([solana_bin, "-u", args.rpc_url, "airdrop", str(args.airdrop_sol), payer_pk])

    start_bal = rpc.get_balance(payer_pk)
    log(f"Payer={payer_pk} start_balance={start_bal} lamports ({start_bal / 1e9:.6f} SOL)")

    pool_sha = sha256_file(args.pool_so)
    verifier_sha = sha256_file(args.verifier_so)
    registry_sha = sha256_file(args.registry_so)
    upload_sha = sha256_file(args.upload_so)
    hashes_path.write_text(json.dumps({
        "aspis_pool": pool_sha,
        "aspis_r1_cost_probe_program": verifier_sha,
        "aspis_registry": registry_sha,
        "aspis_upload": upload_sha,
    }, indent=2) + "\n")

    # 1. Deploy all four programs UPGRADEABLE (--no-finalise-*)
    if not args.skip_deploy:
        deploy_cmd = [
            sys.executable, str(ops_dir / "deploy_v2.py"),
            "--rpc-url", args.rpc_url,
            "--agave-bin", str(args.agave_bin),
            "--authority-keypair", str(payer_kp),
            "--buffer-dir", str(buf_dir),
            "--ledger", str(ledger_path),
            "--out-manifest", str(manifest_path),
            "--pool-so", str(args.pool_so),
            "--pool-keypair", str(pool_kp),
            "--expected-pool-sha256", pool_sha,
            "--verifier-so", str(args.verifier_so),
            "--verifier-keypair", str(verifier_kp),
            "--expected-verifier-sha256", verifier_sha,
            "--registry-so", str(args.registry_so),
            "--registry-keypair", str(registry_kp),
            "--expected-registry-sha256", registry_sha,
            "--upload-so", str(args.upload_so),
            "--upload-keypair", str(upload_kp),
            "--expected-upload-sha256", upload_sha,
            "--no-finalise-verifier",
            "--no-finalise-registry",
            "--no-finalise-upload",
            "--write-retries", str(args.write_retries),
        ]
        if args.allow_devnet:
            deploy_cmd.append("--allow-devnet")
        if args.with_cu_price is not None:
            deploy_cmd.extend(["--with-cu-price", str(args.with_cu_price)])
        log("Deploying all four sBPFv3 programs UPGRADEABLE via ops/deploy_v2.py...")
        proc = subprocess.Popen(deploy_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert proc.stdout is not None
        for line in proc.stdout:
            print(line, end="", flush=True)
        if proc.wait() != 0:
            raise RuntimeError(f"deploy_v2.py exited {proc.returncode}")

    bal_after_deploy = rpc.get_balance(payer_pk)
    log(f"Balance after deploy: {bal_after_deploy} lamports ({bal_after_deploy / 1e9:.6f} SOL)")
    ledger = json.loads(ledger_path.read_text())
    manifest = json.loads(manifest_path.read_text())
    total_tx_fees = 0

    # 2. Generate throwaway test keypairs (SPL mint + 4 SPL accounts + 3 SOL accounts)
    if args.skip_deploy and ledger_path.exists():
        _orig_meta = json.loads(ledger_path.read_text()).get("meta", {})
        if _orig_meta.get("payer_balance_start"):
            start_bal = int(_orig_meta["payer_balance_start"])
            log(f"Resuming with original ledger payer_balance_start={start_bal} lamports ({start_bal / 1e9:.6f} SOL)")
    mint_kp = keys_dir / "spl_mint.json"
    mint_pk = gen_keypair(keygen_bin, mint_kp)
    spl_src_owner_kp = keys_dir / "spl_src_owner.json"
    spl_src_owner_pk = gen_keypair(keygen_bin, spl_src_owner_kp)
    spl_src_kp = keys_dir / "spl_src_acct.json"
    spl_dest_kp = keys_dir / "spl_dest_acct.json"
    spl_wrong_kp = keys_dir / "spl_wrong_dest_acct.json"
    spl_payout_kp = keys_dir / "spl_payout_acct.json"
    spl_dest_owner_kp = keys_dir / "spl_dest_owner.json"
    spl_wrong_owner_kp = keys_dir / "spl_wrong_owner.json"
    spl_payout_owner_kp = keys_dir / "spl_payout_owner.json"
    sol_dest_kp = keys_dir / "sol_dest.json"
    sol_wrong_kp = keys_dir / "sol_wrong_dest.json"
    sol_payout_kp = keys_dir / "sol_payout.json"

    spl_src_pk = gen_keypair(keygen_bin, spl_src_kp)
    spl_dest_pk = gen_keypair(keygen_bin, spl_dest_kp)
    spl_wrong_pk = gen_keypair(keygen_bin, spl_wrong_kp)
    spl_payout_pk = gen_keypair(keygen_bin, spl_payout_kp)
    spl_dest_owner_pk = gen_keypair(keygen_bin, spl_dest_owner_kp)
    spl_wrong_owner_pk = gen_keypair(keygen_bin, spl_wrong_owner_kp)
    spl_payout_owner_pk = gen_keypair(keygen_bin, spl_payout_owner_kp)
    sol_dest_pk = gen_keypair(keygen_bin, sol_dest_kp)
    sol_wrong_pk = gen_keypair(keygen_bin, sol_wrong_kp)
    sol_payout_pk = gen_keypair(keygen_bin, sol_payout_kp)

    # Create SPL mint (6 decimals) and 4 legacy SPL token accounts
    if not (args.resume_existing_assets and rpc.get_account_info(mint_pk) is not None):
        log(f"Creating test SPL mint {mint_pk} (6 decimals)...")
        run_cmd([
            spl_bin, "-u", args.rpc_url, "create-token",
            "--decimals", str(TOKEN_DECIMALS),
            "--mint-authority", payer_pk,
            "--fee-payer", str(payer_kp),
            str(mint_kp),
        ], retries=4, retry_sleep=5.0)
        total_tx_fees += 5000
    else:
        log(f"Reusing existing test SPL mint {mint_pk}")
    mint_info = rpc.get_account_info(mint_pk)
    if not any(a["address"] == mint_pk for a in ledger["accounts"]):
        ledger["accounts"].append({
            "name": "spl_mint", "kind": "spl_mint", "address": mint_pk,
            "rent_lamports": int(mint_info["lamports"]), "recoverable": False, "status": "open",
        })
    created_spl = False
    for name, acct_kp, acct_pk, owner_kp, owner_pk in (
        ("spl_src", spl_src_kp, spl_src_pk, spl_src_owner_kp, spl_src_owner_pk),
        ("spl_dest", spl_dest_kp, spl_dest_pk, spl_dest_owner_kp, spl_dest_owner_pk),
        ("spl_wrong_dest", spl_wrong_kp, spl_wrong_pk, spl_wrong_owner_kp, spl_wrong_owner_pk),
        ("spl_payout", spl_payout_kp, spl_payout_pk, spl_payout_owner_kp, spl_payout_owner_pk),
    ):
        if not (args.resume_existing_assets and rpc.get_account_info(acct_pk) is not None):
            run_cmd([
                spl_bin, "-u", args.rpc_url, "create-account", mint_pk,
                "--owner", owner_pk,
                "--fee-payer", str(payer_kp),
                str(acct_kp),
            ], retries=4, retry_sleep=5.0)
            total_tx_fees += 5000
            created_spl = True
        ainfo = rpc.get_account_info(acct_pk)
        if not any(a["address"] == acct_pk for a in ledger["accounts"]):
            ledger["accounts"].append({
                "name": name, "kind": "spl_token_account", "address": acct_pk,
                "owner_keypair_path": str(owner_kp), "decimals": TOKEN_DECIMALS,
                "rent_lamports": int(ainfo["lamports"]), "recoverable": True, "status": "open",
            })
    src_bal = rpc.get_token_balance(spl_src_pk)
    if src_bal < 204 * 1_000:
        run_cmd([
            spl_bin, "-u", args.rpc_url, "mint", mint_pk, "250", spl_src_pk,
            "--mint-authority", str(payer_kp),
            "--fee-payer", str(payer_kp),
        ], retries=4, retry_sleep=5.0)
        total_tx_fees += 5000
        log("Minted 250.000000 test SPL tokens to spl_src")
    else:
        log(f"Reusing existing spl_src balance: {src_bal} raw units")

    # Fund 3 throwaway test SOL accounts (0.002 SOL each; covers both local 890880 and devnet 329600 rent)
    test_sol_fund = 2_000_000
    for name, kp, pk in (
        ("sol_dest", sol_dest_kp, sol_dest_pk),
        ("sol_wrong_dest", sol_wrong_kp, sol_wrong_pk),
        ("sol_payout", sol_payout_kp, sol_payout_pk),
    ):
        if rpc.get_balance(pk) < test_sol_fund:
            run_cmd([
                solana_bin, "-u", args.rpc_url, "transfer", pk, f"{test_sol_fund / 1e9:.9f}",
                "--from", str(payer_kp), "--fee-payer", str(payer_kp), "--allow-unfunded-recipient",
            ], retries=4, retry_sleep=5.0)
            total_tx_fees += 5000
        if not any(a["address"] == pk for a in ledger["accounts"]):
            ledger["accounts"].append({
                "name": name, "kind": "test_sol_account", "address": pk,
                "keypair_path": str(kp), "rent_lamports": test_sol_fund,
                "recoverable": True, "status": "open",
            })
    save_json_atomic(ledger_path, ledger)

    # 3. Derive addresses, initialise SPL and SOL pools (AS2I), register & freeze Registry V1
    addrs = call_helper(args.helper_bin, {
        "action": "derive_addresses",
        "pool_program": pool_pk,
        "verifier_program": verifier_pk,
        "registry_program": registry_pk,
        "spl_mint": mint_pk,
    })
    lifecycle_records: dict[str, Any] = {"spl": {}, "sol": {}}

    for label, native, asset_id in (("spl", False, 77), ("sol", True, 1)):
        if args.resume_after_checkpoint:
            break
        pinfo = addrs[label]
        init_res = call_helper(args.helper_bin, {
            "action": "build_init_w24",
            "pool_program": pool_pk,
            "registry_program": registry_pk,
            "payer": payer_pk,
            "native": native,
            "spl_mint": mint_pk,
            "domain_hex": DOMAIN_HEX,
            "asset_id": asset_id,
            "immutable_deployment": False,
        })
        tx = send_tx_v1(rpc, args.helper_bin, [payer_kp], [init_res["instruction"]], cu_limit=300_000)
        total_tx_fees += tx["fee_lamports"]
        lifecycle_records[label]["as2i"] = {"signature": tx["signature"], "cu": tx["cu_consumed"], "slot": tx["slot"]}
        log(f"AS2I {label.upper()} OK: master={pinfo['master']} CU={tx['cu_consumed']} sig={tx['signature']}")

        for lname, laddr in (
            (f"{label}_master", pinfo["master"]),
            (f"{label}_vault", pinfo["vault"]),
        ):
            info = rpc.get_account_info(laddr)
            ledger["accounts"].append({
                "name": lname, "kind": "pda", "address": laddr,
                "rent_lamports": int(info["lamports"]), "recoverable": False, "status": "open",
            })
        for idx, lobj in enumerate(pinfo["lanes"]):
            info = rpc.get_account_info(lobj["address"])
            ledger["accounts"].append({
                "name": f"{label}_lane_{idx}", "kind": "pda", "address": lobj["address"],
                "rent_lamports": int(info["lamports"]), "recoverable": False, "status": "open",
            })

        # Registry V1: Initialize -> ScheduleProfile -> wait -> Activate -> Freeze (NO FreezeV2)
        r_init_req = call_helper(args.helper_bin, {
            "action": "build_registry_v1",
            "registry_program": registry_pk,
            "verifier_program": verifier_pk,
            "master": pinfo["master"],
            "authority": reg_auth_pk,
            "payer": payer_pk,
            "activation_slot": 1,
            "min_delay_slots": 1,
        })
        r1 = send_tx_v1(rpc, args.helper_bin, [payer_kp, reg_auth_kp], [r_init_req["init_ix"]], cu_limit=200_000)
        total_tx_fees += r1["fee_lamports"]
        cur_slot = rpc.get_slot("confirmed")
        act_slot = cur_slot + (12 if is_loopback else 30)
        r_req = call_helper(args.helper_bin, {
            "action": "build_registry_v1",
            "registry_program": registry_pk,
            "verifier_program": verifier_pk,
            "master": pinfo["master"],
            "authority": reg_auth_pk,
            "payer": payer_pk,
            "activation_slot": act_slot,
            "min_delay_slots": 1,
        })
        r2 = send_tx_v1(rpc, args.helper_bin, [payer_kp, reg_auth_kp], [r_req["schedule_ix"]], cu_limit=200_000)
        total_tx_fees += r2["fee_lamports"]
        log(f"Waiting for Registry V1 activation slot {act_slot + 1} (current={cur_slot})...")
        wait_for_slot(rpc, act_slot + 1, poll_s=0.5 if is_loopback else 2.0)
        r3 = send_tx_v1(rpc, args.helper_bin, [payer_kp, reg_auth_kp], [r_req["activate_ix"]], cu_limit=200_000)
        r4 = send_tx_v1(rpc, args.helper_bin, [payer_kp, reg_auth_kp], [r_req["freeze_ix"]], cu_limit=200_000)
        total_tx_fees += r3["fee_lamports"] + r4["fee_lamports"]
        lifecycle_records[label]["registry_v1"] = {
            "registry_pda": r_req["registry_pda"],
            "entry_pda": r_req["entry_pda"],
            "init": {"signature": r1["signature"], "cu": r1["cu_consumed"]},
            "schedule": {"signature": r2["signature"], "cu": r2["cu_consumed"], "activation_slot": act_slot},
            "activate": {"signature": r3["signature"], "cu": r3["cu_consumed"]},
            "freeze": {"signature": r4["signature"], "cu": r4["cu_consumed"]},
        }
        log(f"Registry V1 {label.upper()} OK (init={r1['cu_consumed']}, sched={r2['cu_consumed']}, act={r3['cu_consumed']}, freeze={r4['cu_consumed']})")
        for rname, raddr in (
            (f"{label}_registry_v1", r_req["registry_pda"]),
            (f"{label}_entry_v1", r_req["entry_pda"]),
        ):
            rinfo = rpc.get_account_info(raddr)
            ledger["accounts"].append({
                "name": rname, "kind": "pda", "address": raddr,
                "rent_lamports": int(rinfo["lamports"]), "recoverable": False, "status": "open",
            })
        save_json_atomic(ledger_path, ledger)

    # 4. Run ops/authorities.py --registry-v1 snapshot + verify against both pools
    authorities_reports: dict[str, Any] = {}
    for label in ("spl", "sol"):
        pinfo = addrs[label]
        snap_path = out_dir / f"authorities_{label}.json"
        auth_cmd = [
            sys.executable, str(ops_dir / "authorities.py"),
            "--rpc-url", args.rpc_url,
            "--commitment", "confirmed",
            "--registry-v1",
            "--allow-upgradeable",
            "--pool-program", pool_pk,
            "--verifier-program", verifier_pk,
            "--registry-program", registry_pk,
            "--upload-program", upload_pk,
            "--master", pinfo["master"],
            "--registry-account", pinfo["registry_v1"],
            "--entry-account", pinfo["entry_v1"],
            "--expected-hashes", str(hashes_path),
            "--require-pool-authority", payer_pk,
            "--require-all-upgrade-authority", payer_pk,
        ]
        run_cmd([*auth_cmd, "--write-snapshot", str(snap_path)])
        run_cmd([*auth_cmd, "--snapshot", str(snap_path)])
        authorities_reports[label] = json.loads(snap_path.read_text())
        log(f"authorities.py --registry-v1 {label.upper()} snapshot + verify PASS")

    # 5. Deposit 8 notes per pool via AS2D v2 (lanes 0..7 all populated so page0 exists everywhere)
    #    Lanes 0..3 hold spendable 50-unit notes; lanes 4..7 hold 1-unit provisioning notes.
    #    Total deposited per pool = 204 units (0.204 SOL or 204.000000 SPL tokens).
    pool_notes: dict[str, list[dict[str, Any]]] = {"spl": [], "sol": []}
    pool_lane_commits: dict[str, list[list[str]]] = {"spl": [[] for _ in range(8)], "sol": [[] for _ in range(8)]}
    pool_checkpoints: dict[str, dict[str, Any]] = {}

    if args.resume_after_checkpoint:
        # Recompute the eight deterministic notes per pool offline (no transaction is sent),
        # then read checkpoint 0 from the chain.
        _ck_names = {a["name"]: a["address"] for a in ledger["accounts"]}
        for label, native, asset_id in (("spl", False, 77), ("sol", True, 1)):
            lane_counts = [0] * 8
            base_seed = 0x20000000 if not native else 0x10000000
            for lane_id in range(8):
                amount = 50 if lane_id < 4 else 1
                req = {
                    "action": "build_deposit_w24",
                    "pool_program": pool_pk,
                    "payer": payer_pk,
                    "native": native,
                    "asset_id": asset_id,
                    "lane_id": lane_id,
                    "note_seed": base_seed + lane_id + 1,
                    "amount": amount,
                    "encrypted_payload_hex": ("ab" * 32) if lane_id == 0 else "",
                    "lane_leaf_counts": lane_counts,
                }
                if not native:
                    req["spl_mint"] = mint_pk
                    req["source_token_account"] = spl_src_pk
                    req["depositor_authority"] = spl_src_owner_pk
                dep_out = call_helper(args.helper_bin, req)
                lane_counts[lane_id] += 1
                pool_lane_commits[label][lane_id].append(dep_out["note"]["commitment_hex"])
                if lane_id < 4:
                    pool_notes[label].append(dep_out["note"])
            ck_addr = _ck_names[f"{label}_checkpoint_0"]
            ck_info = rpc.get_account_info(ck_addr)
            pool_checkpoints[label] = {
                "address": ck_addr,
                "raw_hex": base64.b64decode(ck_info["data"][0], validate=True).hex(),
            }
            log(f"Resumed {label.upper()}: notes recomputed, checkpoint 0 = {ck_addr}")

    for label, native, asset_id in (("spl", False, 77), ("sol", True, 1)):
        if args.resume_after_checkpoint:
            break
        pinfo = addrs[label]
        lane_counts = [0] * 8
        dep_cus: list[int] = []
        dep_sigs: list[str] = []
        base_seed = 0x20000000 if not native else 0x10000000
        for lane_id in range(8):
            amount = 50 if lane_id < 4 else 1
            payload_hex = ("ab" * 32) if lane_id == 0 else ""
            req = {
                "action": "build_deposit_w24",
                "pool_program": pool_pk,
                "payer": payer_pk,
                "native": native,
                "asset_id": asset_id,
                "lane_id": lane_id,
                "note_seed": base_seed + lane_id + 1,
                "amount": amount,
                "encrypted_payload_hex": payload_hex,
                "lane_leaf_counts": lane_counts,
            }
            if not native:
                req["spl_mint"] = mint_pk
                req["source_token_account"] = spl_src_pk
                req["depositor_authority"] = spl_src_owner_pk
            dep_out = call_helper(args.helper_bin, req)
            signers = [payer_kp] if native else [payer_kp, spl_src_owner_kp]
            tx = send_tx_v1(rpc, args.helper_bin, signers, [dep_out["instruction"]], cu_limit=900_000)
            total_tx_fees += tx["fee_lamports"]
            dep_cus.append(tx["cu_consumed"])
            dep_sigs.append(tx["signature"])
            lane_counts[lane_id] += 1
            pool_lane_commits[label][lane_id].append(dep_out["note"]["commitment_hex"])
            if lane_id < 4:
                pool_notes[label].append(dep_out["note"])
            p0_info = rpc.get_account_info(dep_out["page0_address"])
            ledger["accounts"].append({
                "name": f"{label}_page0_lane_{lane_id}", "kind": "pda",
                "address": dep_out["page0_address"],
                "rent_lamports": int(p0_info["lamports"]), "recoverable": False, "status": "open",
            })
        lifecycle_records[label]["as2d"] = {
            "count": 8,
            "peak_cu": max(dep_cus),
            "cus": dep_cus,
            "signatures": dep_sigs,
        }
        log(f"AS2D v2 {label.upper()} x8 OK (peak CU={max(dep_cus)})")

        # Publish checkpoint 0 (AS2C)
        ckpt_out = call_helper(args.helper_bin, {
            "action": "build_checkpoint_w24",
            "pool_program": pool_pk,
            "master": pinfo["master"],
            "payer": payer_pk,
            "next_checkpoint_sequence": 0,
        })
        tx = send_tx_v1(rpc, args.helper_bin, [payer_kp], [ckpt_out["instruction"]], cu_limit=500_000)
        total_tx_fees += tx["fee_lamports"]
        ckpt_info = rpc.get_account_info(ckpt_out["checkpoint"])
        ckpt_raw = base64.b64decode(ckpt_info["data"][0], validate=True)
        pool_checkpoints[label] = {
            "address": ckpt_out["checkpoint"],
            "raw_hex": ckpt_raw.hex(),
        }
        ledger["accounts"].append({
            "name": f"{label}_checkpoint_0", "kind": "pda",
            "address": ckpt_out["checkpoint"],
            "rent_lamports": int(ckpt_info["lamports"]), "recoverable": False, "status": "open",
        })
        lifecycle_records[label]["as2c"] = {"signature": tx["signature"], "cu": tx["cu_consumed"], "checkpoint": ckpt_out["checkpoint"]}
        log(f"AS2C {label.upper()} checkpoint 0 OK: CU={tx['cu_consumed']} sig={tx['signature']}")
        save_json_atomic(ledger_path, ledger)

    # 6. Execute the 8-payment matrix + 12 negative cases
    litesvm_ref: dict[str, int] = {}
    if args.litesvm_matrix_json and args.litesvm_matrix_json.exists():
        ljson = json.loads(args.litesvm_matrix_json.read_text())
        for row in ljson.get("cases", []):
            litesvm_ref[row["case"]] = int(row["transaction_cu"])

    proof_rent = rpc.get_rent_min(UPLOAD_HEADER_PLUS_PROOF_STAGING_BYTES)
    vcheck_rent = rpc.get_rent_min(VCHECK_BYTES)

    cases = [
        ("SPL-transfer-fee0", "spl", False, 77, False, 0, 10, 0),
        ("SPL-transfer-fee37", "spl", False, 77, False, 37, 10, 1),
        ("SPL-withdrawal-fee0", "spl", False, 77, True, 0, 10, 2),
        ("SPL-withdrawal-fee37", "spl", False, 77, True, 37, 10, 3),
        ("SOL-transfer-fee0", "sol", True, 1, False, 0, 10, 0),
        ("SOL-transfer-fee37", "sol", True, 1, False, 37, 10, 1),
        ("SOL-withdrawal-fee0", "sol", True, 1, True, 0, 10, 2),
        ("SOL-withdrawal-fee37", "sol", True, 1, True, 37, 10, 3),
    ]

    matrix_results: list[dict[str, Any]] = []
    negative_results: list[dict[str, Any]] = []

    for idx, (case_name, label, native, asset_id, withdrawal, fee, pay_amount, note_idx) in enumerate(cases):
        pinfo = addrs[label]
        dest_pk = sol_dest_pk if native else spl_dest_pk
        wrong_pk = sol_wrong_pk if native else spl_wrong_pk
        payout_pk = sol_payout_pk if native else spl_payout_pk
        vault_pk = pinfo["vault"]

        all_lanes_raw = [rpc.get_account_bytes(l["address"]).hex() for l in pinfo["lanes"]]
        tag = f"{args.stage_tag_prefix}{idx}"
        prove_req = {
            "action": "prove_payment",
            "pool_program": pool_pk,
            "verifier_program": verifier_pk,
            "registry_program": registry_pk,
            "upload_program": upload_pk,
            "payer": payer_pk,
            "native": native,
            "withdrawal": withdrawal,
            "fee": fee,
            "amount": pay_amount,
            "asset_id": asset_id,
            "domain_hex": DOMAIN_HEX,
            "destination": dest_pk,
            "wrong_destination": wrong_pk,
            "fee_payout": payout_pk,
            "output_seed": 0x9000 + idx,
            "stage_tag": tag,
            "proof_rent": proof_rent,
            "vcheck_rent": vcheck_rent,
            "proof_cache_dir": str(cache_dir),
            "checkpoint_data_hex": pool_checkpoints[label]["raw_hex"],
            "all_lanes_at_ckpt_commitments": pool_lane_commits[label],
            "note": pool_notes[label][note_idx],
            "all_lanes_data_hex": all_lanes_raw,
            "immutable_deployment": False,
            "prove_seed_hex": secrets.token_hex(32),
        }
        if not native:
            prove_req["spl_mint"] = mint_pk

        log(f"[{idx + 1}/8] Proving {case_name}...")
        p_out = call_helper(args.helper_bin, prove_req)
        log(
            f"[{idx + 1}/8] Proved {case_name}: proof={p_out['proof_bytes']}B "
            f"staged={p_out['staged_bytes']}B prove_ms={p_out['prove_ms']} "
            f"output_lane={p_out['output_lane']} writes={len(p_out['upload_write_ixs'])}"
        )

        # Create staging accounts (proof + vcheck) and record immediately in ledger
        adopted_sig = dict(a.split("=", 1) for a in args.adopt_settled).get(case_name)
        t_stage0 = time.monotonic()
        if adopted_sig is None:
            cs_tx = send_tx_v1(rpc, args.helper_bin, [payer_kp], p_out["create_staging_ixs"], cu_limit=100_000)
            total_tx_fees += cs_tx["fee_lamports"]
        upload_rec = {
            "name": f"upload_staging_{tag}", "kind": "upload_staging",
            "address": p_out["proof_address"], "owner": upload_pk,
            "seed": p_out["proof_seed"], "rent_lamports": proof_rent,
            "recoverable": True, "status": "open",
        }
        vcheck_rec = {
            "name": f"vcheck_{tag}", "kind": "verifier_checkpoint",
            "address": p_out["vcheck_address"], "owner": verifier_pk,
            "seed": p_out["vcheck_seed"], "rent_lamports": vcheck_rent,
            "recoverable": True, "status": "open",
        }
        if adopted_sig is None:
            ledger["accounts"].extend([upload_rec, vcheck_rec])
            save_json_atomic(ledger_path, ledger)
        else:
            # entries written by the earlier invocation
            upload_rec = next(a for a in ledger["accounts"] if a["name"] == upload_rec["name"])
            vcheck_rec = next(a for a in ledger["accounts"] if a["name"] == vcheck_rec["name"])

        # Stage chunks via aspis-upload
        write_ixs = [] if adopted_sig is not None else p_out["upload_write_ixs"]
        if adopted_sig is not None:
            pass
        elif args.upload_concurrency <= 1:
            for wix in write_ixs:
                wtx = send_tx_v1(rpc, args.helper_bin, [payer_kp], [wix], cu_limit=100_000)
                total_tx_fees += wtx["fee_lamports"]
        else:
            def _send_chunk(wix: dict[str, Any]) -> int:
                wtx = send_tx_v1(rpc, args.helper_bin, [payer_kp], [wix], cu_limit=100_000)
                return wtx["fee_lamports"]
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.upload_concurrency) as ex:
                for wfee in ex.map(_send_chunk, write_ixs):
                    total_tx_fees += wfee
        stage_s = time.monotonic() - t_stage0
        staging_tx_count = (1 + len(p_out["upload_write_ixs"])) if adopted_sig is None else 19
        log(f"[{idx + 1}/8] Staged {case_name}: {staging_tx_count} txs in {stage_s:.2f}s")

        # Protected account set for byte-exact negative checks
        protected = {
            "master": pinfo["master"],
            "checkpoint": pool_checkpoints[label]["address"],
            "lane": p_out["lane_address"],
            "page0": p_out["page_address"],
            "marker": p_out["marker_address"],
            "vault": vault_pk,
            "dest": dest_pk,
            "wrong_dest": wrong_pk,
            "payout": payout_pk,
        }

        # Wrong-destination and altered-proof negatives on both fee-37 withdrawals
        if withdrawal and fee == 37:
            snap_before = snapshot_accounts(rpc, protected)
            neg_wd = send_tx_v1(rpc, args.helper_bin, [payer_kp], p_out["wrong_dest_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
            total_tx_fees += neg_wd["fee_lamports"]
            snap_after = snapshot_accounts(rpc, protected)
            assert snap_after == snap_before, f"{case_name} wrong_dest mutated protected account!"
            negative_results.append({
                "case": case_name,
                "kind": "wrong_destination",
                "signature": neg_wd["signature"],
                "slot": neg_wd["slot"],
                "cu_consumed": neg_wd["cu_consumed"],
                "err": neg_wd["err"],
                "state_unchanged": True,
            })
            log(f"  NEG wrong_destination rejected: CU={neg_wd['cu_consumed']} err={neg_wd['err']} sig={neg_wd['signature']}")

            flip_tx = send_tx_v1(rpc, args.helper_bin, [payer_kp], [p_out["flip_proof_ix"]], cu_limit=50_000)
            total_tx_fees += flip_tx["fee_lamports"]
            snap_before = snapshot_accounts(rpc, protected)
            neg_ap = send_tx_v1(rpc, args.helper_bin, [payer_kp], p_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
            total_tx_fees += neg_ap["fee_lamports"]
            snap_after = snapshot_accounts(rpc, protected)
            assert snap_after == snap_before, f"{case_name} altered_proof mutated protected account!"
            restore_tx = send_tx_v1(rpc, args.helper_bin, [payer_kp], [p_out["restore_proof_ix"]], cu_limit=50_000)
            total_tx_fees += restore_tx["fee_lamports"]
            negative_results.append({
                "case": case_name,
                "kind": "altered_proof",
                "signature": neg_ap["signature"],
                "slot": neg_ap["slot"],
                "cu_consumed": neg_ap["cu_consumed"],
                "err": neg_ap["err"],
                "state_unchanged": True,
            })
            log(f"  NEG altered_proof rejected: CU={neg_ap['cu_consumed']} err={neg_ap['err']} sig={neg_ap['signature']}")

        # Record balances before settlement
        def _bal(pk: str) -> int:
            return rpc.get_balance(pk) if native else rpc.get_token_balance(pk)

        v0, d0, p0 = _bal(vault_pk), _bal(dest_pk), _bal(payout_pk)

        # Settle verification + pool transition in ONE TxV1 transaction
        if adopted_sig is None:
            settle = send_tx_v1(rpc, args.helper_bin, [payer_kp], p_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, simulate_first=True)
        else:
            _tx = rpc.confirm_and_fetch(adopted_sig)
            _m = _tx["meta"]
            assert _m["err"] is None
            settle = {
                "signature": adopted_sig, "slot": int(_tx["slot"]), "err": None,
                "cu_consumed": int(_m["computeUnitsConsumed"]), "fee_lamports": int(_m["fee"]),
                "wire_bytes": None, "return_data": b"", "logs": [], "simulation": None,
            }
        total_tx_fees += settle["fee_lamports"]
        cu_used = settle["cu_consumed"]
        assert cu_used <= SETTLE_CU_LIMIT, f"{case_name} CU {cu_used} > {SETTLE_CU_LIMIT}"
        # Return data: Edgenet metadata omits it, so it comes from the simulation run just before the send.
        sim = settle.get("simulation")
        ret_data = settle["return_data"] or (sim["return_data"] if sim else b"")
        ret_sha = hashlib.sha256(ret_data).hexdigest()
        if sim is not None:
            assert sim["err"] is None, f"{case_name} pre-send simulation failed: {sim['err']}"
            ret_source = "simulateTransaction immediately before send (Edgenet metadata has no returnData)"
            assert len(ret_data) == 888 and ret_sha == p_out["expected_return_data_sha256"], (
                f"{case_name} return data mismatch: len={len(ret_data)} got={ret_sha} exp={p_out['expected_return_data_sha256']}"
            )
        else:
            ret_source = "not available: settlement adopted from an earlier invocation; Edgenet metadata has no returnData"
        v1, d1, p1 = _bal(vault_pk), _bal(dest_pk), _bal(payout_pk)
        unit = 1_000_000 if native else 1_000
        exp_out = (pay_amount if withdrawal else 0) * unit
        exp_fee = fee * unit
        assert (v0 - v1) == exp_out + exp_fee, f"{case_name} vault delta {v0 - v1} != {exp_out + exp_fee}"
        assert (d1 - d0) == exp_out, f"{case_name} dest delta {d1 - d0} != {exp_out}"
        assert (p1 - p0) == exp_fee, f"{case_name} payout delta {p1 - p0} != {exp_fee}"

        marker_info = rpc.get_account_info(p_out["marker_address"])
        assert marker_info is not None
        marker_raw = base64.b64decode(marker_info["data"][0], validate=True)
        assert len(marker_raw) == 48 and marker_raw[:8] == b"ASNF24V1"
        ledger["accounts"].append({
            "name": f"{label}_marker_{tag}", "kind": "pda",
            "address": p_out["marker_address"],
            "rent_lamports": int(marker_info["lamports"]), "recoverable": False, "status": "open",
        })

        # Replay negative test (with distinct cu_limit so distinct tx signature)
        snap_before = snapshot_accounts(rpc, protected)
        neg_rep = send_tx_v1(rpc, args.helper_bin, [payer_kp], p_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT - 1, expect_fail=True)
        total_tx_fees += neg_rep["fee_lamports"]
        snap_after = snapshot_accounts(rpc, protected)
        assert snap_after == snap_before, f"{case_name} replay mutated protected account!"
        negative_results.append({
            "case": case_name,
            "kind": "replay",
            "signature": neg_rep["signature"],
            "slot": neg_rep["slot"],
            "cu_consumed": neg_rep["cu_consumed"],
            "err": neg_rep["err"],
            "state_unchanged": True,
        })
        log(f"  NEG replay rejected: CU={neg_rep['cu_consumed']} err={neg_rep['err']} sig={neg_rep['signature']}")

        # Close upload staging & verifier checkpoint immediately after case
        cp_tx = send_tx_v1(rpc, args.helper_bin, [payer_kp], p_out["close_staging_ixs"], cu_limit=100_000)
        total_tx_fees += cp_tx["fee_lamports"]
        upload_rec["status"] = "closed"
        upload_rec["lamports_recovered"] = proof_rent
        upload_rec["close_signature"] = cp_tx["signature"]
        vcheck_rec["status"] = "closed"
        vcheck_rec["lamports_recovered"] = vcheck_rent
        vcheck_rec["close_signature"] = cp_tx["signature"]
        save_json_atomic(ledger_path, ledger)

        lsvm_cu = litesvm_ref.get(case_name)
        delta_cu = (cu_used - lsvm_cu) if lsvm_cu is not None else None
        matrix_results.append({
            "case": case_name,
            "asset": label.upper(),
            "operation": "withdrawal" if withdrawal else "transfer",
            "fee": fee,
            "amount": pay_amount,
            "proof_bytes": p_out["proof_bytes"],
            "staged_bytes": p_out["staged_bytes"],
            "proof_sha256": p_out["proof_sha256"],
            "prove_ms": p_out["prove_ms"],
            "staging_tx_count": staging_tx_count,
            "staging_seconds": round(stage_s, 3),
            "settle_tx_bytes": settle["wire_bytes"],
            "signature": settle["signature"],
            "slot": settle["slot"],
            "cu_consumed": cu_used,
            "cu_limit": SETTLE_CU_LIMIT,
            "headroom_below_1300000": 1_300_000 - cu_used,
            "litesvm_cu": lsvm_cu,
            "delta_vs_litesvm": delta_cu,
            "return_data_bytes": len(ret_data),
            "return_data_sha256": ret_sha,
            "return_data_source": ret_source,
            "simulated_units_before_send": (sim or {}).get("units_consumed"),
            "marker_address": p_out["marker_address"],
            "marker_bytes": len(marker_raw),
            "output_lane": p_out["output_lane"],
            "replay_rejected": True,
        })
        log(
            f"[{idx + 1}/8] SETTLED {case_name}: CU={cu_used} (headroom={1_300_000 - cu_used}, "
            f"litesvm={lsvm_cu}, delta={delta_cu}) sig={settle['signature']}"
        )

    # 7. Run ops/recover.py (WITHOUT --close-programs so programs/pools/vaults stay deployed)
    bal_before_recovery = rpc.get_balance(payer_pk)
    rec_cmd = [
        sys.executable, str(ops_dir / "recover.py"),
        "--rpc-url", args.rpc_url,
        "--authority-keypair", str(payer_kp),
        "--helper-bin", str(args.helper_bin),
        "--agave-bin", str(args.agave_bin),
        "--ledger", str(ledger_path),
    ]
    if args.allow_devnet:
        rec_cmd.append("--allow-devnet")
    log("Running ops/recover.py (keeping programs, pools, and vaults deployed)...")
    proc = subprocess.Popen(rec_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert proc.stdout is not None
    for line in proc.stdout:
        print(line, end="", flush=True)
    if proc.wait() != 0:
        raise RuntimeError(f"recover.py exited {proc.returncode}")

    bal_after_recovery = rpc.get_balance(payer_pk)
    ledger_final = json.loads(ledger_path.read_text())
    sol_vault_final = rpc.get_balance(addrs["sol"]["vault"])
    sol_vault_rent = next(a["rent_lamports"] for a in ledger_final["accounts"] if a["name"] == "sol_vault")
    sol_vault_principal = sol_vault_final - sol_vault_rent
    open_prog_rent = sum(
        int(p["program_rent_lamports"]) + int(p["programdata_rent_lamports"])
        for p in ledger_final["programs"]
    )
    unrec_pda_rent = sum(
        int(a["rent_lamports"]) for a in ledger_final["accounts"] if not a.get("recoverable")
    )
    net_spent = start_bal - bal_after_recovery
    reconciled_fees = net_spent - open_prog_rent - unrec_pda_rent - sol_vault_principal

    evidence = {
        "cluster": "devnet" if genesis == DEVNET_GENESIS else "local_solana_test_validator",
        "genesis_hash": genesis,
        "solana_core": version_info.get("solana-core"),
        "rpc_url": "https://api.devnet.solana.com" if genesis == DEVNET_GENESIS else "http://127.0.0.1",
        "payer": payer_pk,
        "registry_governance": reg_auth_pk,
        "programs": {
            "aspis_pool": {
                "program_id": pool_pk,
                "programdata_address": manifest["programs"]["aspis_pool"]["programdata_address"],
                "elf_bytes": manifest["programs"]["aspis_pool"]["elf_bytes"],
                "elf_sha256": pool_sha,
                "upgrade_authority": manifest["programs"]["aspis_pool"]["upgrade_authority"],
            },
            "aspis_r1_cost_probe_program": {
                "program_id": verifier_pk,
                "programdata_address": manifest["programs"]["aspis_r1_cost_probe_program"]["programdata_address"],
                "elf_bytes": manifest["programs"]["aspis_r1_cost_probe_program"]["elf_bytes"],
                "elf_sha256_id_bound": verifier_sha,
                "upgrade_authority": manifest["programs"]["aspis_r1_cost_probe_program"]["upgrade_authority"],
            },
            "aspis_registry": {
                "program_id": registry_pk,
                "programdata_address": manifest["programs"]["aspis_registry"]["programdata_address"],
                "elf_bytes": manifest["programs"]["aspis_registry"]["elf_bytes"],
                "elf_sha256": registry_sha,
                "upgrade_authority": manifest["programs"]["aspis_registry"]["upgrade_authority"],
            },
            "aspis_upload": {
                "program_id": upload_pk,
                "programdata_address": manifest["programs"]["aspis_upload"]["programdata_address"],
                "elf_bytes": manifest["programs"]["aspis_upload"]["elf_bytes"],
                "elf_sha256": upload_sha,
                "upgrade_authority": manifest["programs"]["aspis_upload"]["upgrade_authority"],
            },
        },
        "pools": {
            "spl": {
                "mint": mint_pk,
                "master": addrs["spl"]["master"],
                "vault": addrs["spl"]["vault"],
                "registry_v1": addrs["spl"]["registry_v1"],
                "entry_v1": addrs["spl"]["entry_v1"],
                "checkpoint_0": pool_checkpoints["spl"]["address"],
            },
            "sol": {
                "master": addrs["sol"]["master"],
                "vault": addrs["sol"]["vault"],
                "registry_v1": addrs["sol"]["registry_v1"],
                "entry_v1": addrs["sol"]["entry_v1"],
                "checkpoint_0": pool_checkpoints["sol"]["address"],
            },
        },
        "lifecycle": lifecycle_records,
        "matrix": matrix_results,
        "negatives": negative_results,
        "authorities": authorities_reports,
        "lamport_ledger": {
            "payer_start": start_bal,
            "payer_after_deploy": bal_after_deploy,
            "payer_before_recovery": bal_before_recovery,
            "payer_after_recovery": bal_after_recovery,
            "recovered_by_recover_py": bal_after_recovery - bal_before_recovery,
            "open_upgradeable_programs_rent": open_prog_rent,
            "unrecoverable_pdas_and_mint_rent": unrec_pda_rent,
            "sol_vault_rent_only": sol_vault_rent,
            "sol_vault_unwithdrawn_principal": sol_vault_principal,
            "total_net_spent": net_spent,
            "tracked_tx_fees_estimate": total_tx_fees,
            "reconciled_total_tx_fees": reconciled_fees,
            "open_buffers_remaining": ledger_final["recovery"]["open_buffers_remaining"],
            "recovery_summary": ledger_final["recovery"]["summary_lamports"],
            "per_program": [
                {
                    "name": p["name"],
                    "program_id": p["program_id"],
                    "elf_bytes": p["elf_bytes"],
                    "program_rent_lamports": p["program_rent_lamports"],
                    "programdata_rent_lamports": p["programdata_rent_lamports"],
                    "upgrade_authority": p["upgrade_authority"],
                    "status": p["status"],
                }
                for p in ledger_final["programs"]
            ],
        },
    }
    save_json_atomic(out_dir / "devnet5_evidence.json", evidence)
    log(
        f"COMPLETE: peak_cu={max(r['cu_consumed'] for r in matrix_results)} "
        f"negatives={len(negative_results)}/12 "
        f"net_spent={net_spent} lamports ({net_spent / 1e9:.6f} SOL) "
        f"reconciled_fees={reconciled_fees}"
    )


if __name__ == "__main__":
    main()
