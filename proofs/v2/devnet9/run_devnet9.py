#!/usr/bin/env python3
"""End-to-end runner for Aspis V2-PIN-9 on local Agave 4.4.2 and Solana devnet.

Deploys all four sBPFv3 programs UPGRADEABLE with --max-len equal to the exact
ELF byte length (never running Registry FreezeV2 and never making any program
immutable), initialises native SOL and legacy SPL width-24 pools (AS2I),
registers and freezes Registry V1 PDAs (Initialize -> ScheduleProfile ->
Activate -> Freeze), deposits and publishes checkpoint 0 (phase `setup`); then
(phase `matrix`) runs the 8-payment matrix (SOL/SPL x transfer/withdrawal x fee
0/37) with each payment staged via aspis-upload and settled in ONE TxV1
transaction within 1,299,999 CU, the V2-PIN-5 negative set (replay, wrong
destination, altered proof), the V2-PIN-6 expiry cases (expired payment,
boundary-targeted payment, tampered expiry) and the retired width-8 instruction
negatives, all with skipPreflight, then ops/authorities.py snapshots and
ops/recover.py (without --close-programs).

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
DOMAIN_HEX = "8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64"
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
        raise RuntimeError(f"v2_devnet9_helper failed: {proc.stderr}")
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
    either: bool = False,
    tx_retries: int = 4,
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
        try:
            sig = rpc.send_raw_tx(wire, skip_preflight=expect_fail or either)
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
        if expect_fail or (either and err is not None):
            if expect_fail and err is None:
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


EXPIRED_CODE = 0x4153203B  # PaymentExpired, 1,095,966,779
REPLAY_CODE = 0x41532026
EXPIRY_OFFSET_IN_ASQ2 = 113 + 312  # payment bytes start at 113 in the ASQ2 instruction data; expiry is bytes 312..315


def err_has_custom(err: Any, code: int) -> bool:
    return err is not None and json.dumps(err).find(f'"Custom": {code}') >= 0


def err_has_text(err: Any, text: str) -> bool:
    return err is not None and text in json.dumps(err)


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Aspis V2-PIN-9 devnet / local validator runner")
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
    ap.add_argument("--registry-keypair", type=Path, default=None)
    ap.add_argument("--upload-keypair", type=Path, default=None)
    ap.add_argument("--reuse-registry", default=None, help="Reuse an existing on-chain Registry program ID")
    ap.add_argument("--reuse-upload", default=None, help="Reuse an existing on-chain Upload program ID")
    ap.add_argument("--spl-mint-keypair", type=Path, default=None, help="Use a pre-ground SPL mint keypair (e.g. bump 241)")
    ap.add_argument("--skip-nksplit-11", action="store_true")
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
    ap.add_argument("--phase", choices=["setup", "matrix", "all"], default="all")
    ap.add_argument("--expiry-window", type=int, default=1000, help="expiry slots after the proving start for ordinary payments")
    ap.add_argument("--short-window", type=int, default=150, help="expiry slots after the proving start for expired-payment tests")
    ap.add_argument("--boundary-window", type=int, default=280, help="expiry slots after the proving start for boundary-targeted payments")
    ap.add_argument("--boundary-attempts", type=int, default=3)
    ap.add_argument("--boundary-lead", type=int, default=2, help="send the boundary settlement when the confirmed slot reaches expiry minus this")
    return ap.parse_args()


class Ctx:
    pass


def make_ctx(args: argparse.Namespace) -> Ctx:
    c = Ctx()
    c.args = args
    parsed = urllib.parse.urlparse(args.rpc_url)
    c.is_loopback = parsed.hostname in ("127.0.0.1", "localhost", "::1")
    if not c.is_loopback and not args.allow_devnet:
        raise SystemExit(f"REFUSING non-loopback RPC {parsed.hostname!r} without --allow-devnet")
    c.rpc = RpcClient(args.rpc_url, min_interval=args.rpc_min_interval)
    c.genesis = c.rpc.get_genesis_hash()
    if c.genesis == MAINNET_GENESIS:
        raise SystemExit("REFUSING mainnet unconditionally")
    if c.genesis == DEVNET_GENESIS and not args.allow_devnet:
        raise SystemExit("REFUSING devnet without --allow-devnet")
    c.version_info = c.rpc.get_version()
    log(f"Connected to RPC (cluster={c.version_info.get('solana-core')}, genesis={c.genesis})")
    c.ops_dir = Path(__file__).resolve().parent.parent / "ops"
    c.solana_bin = str(args.agave_bin / "solana")
    c.keygen_bin = str(args.agave_bin / "solana-keygen")
    c.spl_bin = str(args.agave_bin / "spl-token")
    c.out_dir = args.out_dir.resolve()
    c.keys_dir = c.out_dir / "keys"
    c.buf_dir = c.out_dir / "buffers"
    c.cache_dir = c.out_dir / "proof-cache"
    c.keys_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(c.keys_dir, 0o700)
    c.buf_dir.mkdir(parents=True, exist_ok=True)
    c.cache_dir.mkdir(parents=True, exist_ok=True)
    c.ledger_path = c.out_dir / "rent_ledger.json"
    c.manifest_path = c.out_dir / "deploy_manifest.json"
    c.hashes_path = c.out_dir / "expected_hashes.json"
    c.state_path = c.out_dir / "setup_state.json"
    c.payer_kp = args.payer_keypair.resolve()
    c.reg_auth_kp = args.registry_governance_keypair.resolve()
    c.pool_kp = args.pool_keypair.resolve()
    c.verifier_kp = args.verifier_keypair.resolve()
    c.registry_kp = args.registry_keypair.resolve() if args.registry_keypair else None
    c.upload_kp = args.upload_keypair.resolve() if args.upload_keypair else None
    pk = lambda p: run_cmd([c.keygen_bin, "pubkey", str(p)]).stdout.strip()
    c.payer_pk = pk(c.payer_kp)
    c.reg_auth_pk = pk(c.reg_auth_kp)
    c.pool_pk = pk(c.pool_kp)
    c.verifier_pk = pk(c.verifier_kp)
    c.registry_pk = args.reuse_registry or pk(c.registry_kp)
    c.upload_pk = args.reuse_upload or pk(c.upload_kp)
    c.pool_sha = sha256_file(args.pool_so)
    c.verifier_sha = sha256_file(args.verifier_so)
    c.registry_sha = sha256_file(args.registry_so)
    c.upload_sha = sha256_file(args.upload_so)
    c.hashes_path.write_text(json.dumps({
        "aspis_pool": c.pool_sha,
        "aspis_r1_cost_probe_program": c.verifier_sha,
        "aspis_registry": c.registry_sha,
        "aspis_upload": c.upload_sha,
    }, indent=2) + "\n")
    # throwaway test accounts (key files are created in setup, reused in matrix)
    c.mint_kp = args.spl_mint_keypair.resolve() if args.spl_mint_keypair else (c.keys_dir / "spl_mint.json")
    c.spl_src_owner_kp = c.keys_dir / "spl_src_owner.json"
    c.spl_src_kp = c.keys_dir / "spl_src_acct.json"
    c.spl_dest_kp = c.keys_dir / "spl_dest_acct.json"
    c.spl_wrong_kp = c.keys_dir / "spl_wrong_dest_acct.json"
    c.spl_payout_kp = c.keys_dir / "spl_payout_acct.json"
    c.spl_dest_owner_kp = c.keys_dir / "spl_dest_owner.json"
    c.spl_wrong_owner_kp = c.keys_dir / "spl_wrong_owner.json"
    c.spl_payout_owner_kp = c.keys_dir / "spl_payout_owner.json"
    c.sol_dest_kp = c.keys_dir / "sol_dest.json"
    c.sol_wrong_kp = c.keys_dir / "sol_wrong_dest.json"
    c.sol_payout_kp = c.keys_dir / "sol_payout.json"
    c.mint_pk = gen_keypair(c.keygen_bin, c.mint_kp)
    c.spl_src_owner_pk = gen_keypair(c.keygen_bin, c.spl_src_owner_kp)
    c.spl_src_pk = gen_keypair(c.keygen_bin, c.spl_src_kp)
    c.spl_dest_pk = gen_keypair(c.keygen_bin, c.spl_dest_kp)
    c.spl_wrong_pk = gen_keypair(c.keygen_bin, c.spl_wrong_kp)
    c.spl_payout_pk = gen_keypair(c.keygen_bin, c.spl_payout_kp)
    c.spl_dest_owner_pk = gen_keypair(c.keygen_bin, c.spl_dest_owner_kp)
    c.spl_wrong_owner_pk = gen_keypair(c.keygen_bin, c.spl_wrong_owner_kp)
    c.spl_payout_owner_pk = gen_keypair(c.keygen_bin, c.spl_payout_owner_kp)
    c.sol_dest_pk = gen_keypair(c.keygen_bin, c.sol_dest_kp)
    c.sol_wrong_pk = gen_keypair(c.keygen_bin, c.sol_wrong_kp)
    c.sol_payout_pk = gen_keypair(c.keygen_bin, c.sol_payout_kp)
    return c


def setup_phase(c: Ctx) -> dict[str, Any]:
    args, rpc = c.args, c.rpc
    if args.airdrop_sol > 0:
        if not c.is_loopback:
            raise SystemExit("REFUSING --airdrop-sol on non-loopback cluster")
        log(f"Airdropping {args.airdrop_sol} SOL to local payer {c.payer_pk}")
        run_cmd([c.solana_bin, "-u", args.rpc_url, "airdrop", str(args.airdrop_sol), c.payer_pk])
    start_bal = rpc.get_balance(c.payer_pk)
    log(f"Payer={c.payer_pk} start_balance={start_bal} lamports ({start_bal / 1e9:.6f} SOL)")

    # 1. Deploy fresh Pool & Verifier (reusing verified on-chain Registry & Upload when requested)
    if not args.skip_deploy:
        import tempfile, struct
        B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
        def b58enc(raw: bytes) -> str:
            n = int.from_bytes(raw, "big")
            out = ""
            while n:
                n, rem = divmod(n, 58)
                out = B58[rem] + out
            return "1" * (len(raw) - len(raw.lstrip(b"\x00"))) + out
        def inspect_prog(pid: str) -> tuple[str, str | None, str, int, int, int]:
            acct = rpc.get_account_info(pid)
            assert acct is not None and acct.get("executable"), f"Program {pid} missing"
            pdata = base64.b64decode(acct["data"][0], validate=True)
            assert pdata[:4] == b"\x02\x00\x00\x00" and len(pdata) == 36
            pd_addr = b58enc(pdata[4:36])
            pd_acct = rpc.get_account_info(pd_addr)
            assert pd_acct is not None
            pd_bytes = base64.b64decode(pd_acct["data"][0], validate=True)
            assert pd_bytes[:4] == b"\x03\x00\x00\x00" and len(pd_bytes) > 45
            auth = b58enc(pd_bytes[13:45]) if pd_bytes[12] == 1 else None
            payload = pd_bytes[45:]
            return pd_addr, auth, hashlib.sha256(payload).hexdigest(), len(payload), int(acct["lamports"]), int(pd_acct["lamports"])

        ledger = {
            "meta": {
                "created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                "genesis_hash": c.genesis,
                "authority": c.payer_pk,
                "payer": c.payer_pk,
                "authority_balance_start": start_bal,
                "payer_balance_start": start_bal,
            },
            "programs": [],
            "buffers": [],
            "accounts": [],
            "transactions": [],
            "recovery": None,
        }
        save_json_atomic(c.ledger_path, ledger)
        manifest_progs: dict[str, Any] = {}
        extra_fee = ["--with-compute-unit-price", str(args.with_cu_price)] if args.with_cu_price is not None else []
        for rname, rpid, rsha in (
            ("aspis_registry", args.reuse_registry, c.registry_sha),
            ("aspis_upload", args.reuse_upload, c.upload_sha),
        ):
            if rpid:
                pd_addr, on_auth, pd_sha, elf_len, p_rent, pd_rent = inspect_prog(rpid)
                assert pd_sha == rsha, f"Reused {rname} ({rpid}) SHA mismatch: {pd_sha} != {rsha}"
                assert on_auth == c.payer_pk, f"Reused {rname} ({rpid}) authority {on_auth} != {c.payer_pk}"
                manifest_progs[rname] = {
                    "program_id": rpid, "programdata_address": pd_addr, "elf_bytes": elf_len,
                    "sha256": pd_sha, "upgrade_authority": on_auth, "reused": True,
                }
                log(f"Reused on-chain {rname}: id={rpid} bytes={elf_len} sha256={pd_sha[:16]}.. auth={on_auth}")

        to_deploy = []
        if not args.reuse_registry:
            to_deploy.append(("aspis_registry", args.registry_so.resolve(), c.registry_kp, c.registry_pk, c.registry_sha))
        if not args.reuse_upload:
            to_deploy.append(("aspis_upload", args.upload_so.resolve(), c.upload_kp, c.upload_pk, c.upload_sha))
        to_deploy.append(("aspis_pool", args.pool_so.resolve(), c.pool_kp, c.pool_pk, c.pool_sha))
        to_deploy.append(("aspis_r1_cost_probe_program", args.verifier_so.resolve(), c.verifier_kp, c.verifier_pk, c.verifier_sha))

        for name, so_path, prog_kp, prog_id, exp_sha in to_deploy:
            raw_elf = so_path.read_bytes()
            assert raw_elf[:4] == b"\x7fELF" and struct.unpack_from("<I", raw_elf, 48)[0] == 0x3, f"not sBPFv3: {so_path}"
            elf_len = len(raw_elf)
            assert sha256_file(so_path) == exp_sha
            buf_kp = c.buf_dir / f"buffer-{name}.json"
            buf_pk = gen_keypair(c.keygen_bin, buf_kp)
            buf_rent = rpc.get_rent_min(37 + elf_len)
            buf_rec = {"name": name, "address": buf_pk, "keypair_path": str(buf_kp), "rent_lamports": buf_rent, "status": "writing"}
            ledger["buffers"].append(buf_rec)
            save_json_atomic(c.ledger_path, ledger)
            log(f"Writing buffer {buf_pk} for {name} ({elf_len} B, max-len={elf_len})...")
            wrote = False
            for attempt in range(1, args.write_retries + 1):
                proc = run_cmd([
                    c.solana_bin, "-u", args.rpc_url, "program", "write-buffer", str(so_path),
                    "--buffer", str(buf_kp), "--keypair", str(c.payer_kp), "--buffer-authority", str(c.payer_kp),
                    "--max-len", str(elf_len), *extra_fee,
                ], check=False)
                if proc.returncode == 0:
                    wrote = True
                    break
                log(f"write-buffer attempt {attempt}/{args.write_retries} failed for {name}: {proc.stderr.strip()[:160]}")
                time.sleep(10)
            if not wrote:
                buf_rec["status"] = "open_failed"
                save_json_atomic(c.ledger_path, ledger)
                raise RuntimeError(f"write-buffer failed for {name}; buffer {buf_pk} recorded for recovery")
            log(f"Deploying {name} ({prog_id}) from buffer {buf_pk}...")
            run_cmd([
                c.solana_bin, "-u", args.rpc_url, "program", "deploy",
                "--buffer", str(buf_kp), "--program-id", str(prog_kp),
                "--keypair", str(c.payer_kp), "--upgrade-authority", str(c.payer_kp),
                "--max-len", str(elf_len), *extra_fee,
            ], retries=3, retry_sleep=5.0)
            buf_rec["status"] = "consumed_by_deploy"
            save_json_atomic(c.ledger_path, ledger)
            with tempfile.TemporaryDirectory() as td:
                dp = Path(td) / f"{name}.so"
                run_cmd([c.solana_bin, "-u", args.rpc_url, "program", "dump", prog_id, str(dp)], retries=3)
                assert sha256_file(dp) == exp_sha, f"dump SHA mismatch for {name}"
            pd_addr, on_auth, pd_sha, _, p_rent_live, pd_rent_live = inspect_prog(prog_id)
            assert pd_sha == exp_sha and on_auth == c.payer_pk
            prog_rec = {
                "name": name, "program_id": prog_id, "programdata_address": pd_addr,
                "elf_bytes": elf_len, "sha256": exp_sha, "upgrade_authority": on_auth,
                "program_rent_lamports": p_rent_live, "programdata_rent_lamports": pd_rent_live,
                "recoverable": True, "status": "open", "reused": False,
            }
            ledger["programs"].append(prog_rec)
            manifest_progs[name] = prog_rec
            save_json_atomic(c.ledger_path, ledger)
            log(f"Deployed UPGRADEABLE {name}: id={prog_id} pd={pd_addr} bytes={elf_len} sha256={exp_sha[:16]}..")
        save_json_atomic(c.manifest_path, {"genesis_hash": c.genesis, "programs": manifest_progs})

    bal_after_deploy = rpc.get_balance(c.payer_pk)
    log(f"Balance after deploy: {bal_after_deploy} lamports ({bal_after_deploy / 1e9:.6f} SOL)")
    ledger = json.loads(c.ledger_path.read_text())
    total_tx_fees = 0
    if args.skip_deploy and c.ledger_path.exists():
        _orig_meta = ledger.get("meta", {})
        if _orig_meta.get("payer_balance_start"):
            start_bal = int(_orig_meta["payer_balance_start"])
            log(f"Resuming with original ledger payer_balance_start={start_bal} lamports ({start_bal / 1e9:.6f} SOL)")

    # 2. Test SPL mint + 4 SPL accounts + 3 SOL accounts
    if not (args.resume_existing_assets and rpc.get_account_info(c.mint_pk) is not None):
        log(f"Creating test SPL mint {c.mint_pk} (6 decimals)...")
        run_cmd([
            c.spl_bin, "-u", args.rpc_url, "create-token",
            "--decimals", str(TOKEN_DECIMALS),
            "--mint-authority", c.payer_pk,
            "--fee-payer", str(c.payer_kp),
            str(c.mint_kp),
        ], retries=4, retry_sleep=5.0)
        total_tx_fees += 5000
    else:
        log(f"Reusing existing test SPL mint {c.mint_pk}")
    mint_info = rpc.get_account_info(c.mint_pk)
    if not any(a["address"] == c.mint_pk for a in ledger["accounts"]):
        ledger["accounts"].append({
            "name": "spl_mint", "kind": "spl_mint", "address": c.mint_pk,
            "rent_lamports": int(mint_info["lamports"]), "recoverable": False, "status": "open",
        })
    for name, acct_kp, acct_pk, owner_kp, owner_pk in (
        ("spl_src", c.spl_src_kp, c.spl_src_pk, c.spl_src_owner_kp, c.spl_src_owner_pk),
        ("spl_dest", c.spl_dest_kp, c.spl_dest_pk, c.spl_dest_owner_kp, c.spl_dest_owner_pk),
        ("spl_wrong_dest", c.spl_wrong_kp, c.spl_wrong_pk, c.spl_wrong_owner_kp, c.spl_wrong_owner_pk),
        ("spl_payout", c.spl_payout_kp, c.spl_payout_pk, c.spl_payout_owner_kp, c.spl_payout_owner_pk),
    ):
        if not (args.resume_existing_assets and rpc.get_account_info(acct_pk) is not None):
            run_cmd([
                c.spl_bin, "-u", args.rpc_url, "create-account", c.mint_pk,
                "--owner", owner_pk,
                "--fee-payer", str(c.payer_kp),
                str(acct_kp),
            ], retries=4, retry_sleep=5.0)
            total_tx_fees += 5000
        ainfo = rpc.get_account_info(acct_pk)
        if not any(a["address"] == acct_pk for a in ledger["accounts"]):
            ledger["accounts"].append({
                "name": name, "kind": "spl_token_account", "address": acct_pk,
                "owner_keypair_path": str(owner_kp), "decimals": TOKEN_DECIMALS,
                "rent_lamports": int(ainfo["lamports"]), "recoverable": True, "status": "open",
            })
    src_bal = rpc.get_token_balance(c.spl_src_pk)
    if src_bal < 204 * 1_000:
        run_cmd([
            c.spl_bin, "-u", args.rpc_url, "mint", c.mint_pk, "1000", c.spl_src_pk,
            "--mint-authority", str(c.payer_kp),
            "--fee-payer", str(c.payer_kp),
        ], retries=4, retry_sleep=5.0)
        total_tx_fees += 5000
        log("Minted 1000.000000 test SPL tokens to spl_src")
    else:
        log(f"Reusing existing spl_src balance: {src_bal} raw units")

    test_sol_fund = 2_000_000
    for name, kp, pk in (
        ("sol_dest", c.sol_dest_kp, c.sol_dest_pk),
        ("sol_wrong_dest", c.sol_wrong_kp, c.sol_wrong_pk),
        ("sol_payout", c.sol_payout_kp, c.sol_payout_pk),
    ):
        if rpc.get_balance(pk) < test_sol_fund:
            run_cmd([
                c.solana_bin, "-u", args.rpc_url, "transfer", pk, f"{test_sol_fund / 1e9:.9f}",
                "--from", str(c.payer_kp), "--fee-payer", str(c.payer_kp), "--allow-unfunded-recipient",
            ], retries=4, retry_sleep=5.0)
            total_tx_fees += 5000
        if not any(a["address"] == pk for a in ledger["accounts"]):
            ledger["accounts"].append({
                "name": name, "kind": "test_sol_account", "address": pk,
                "keypair_path": str(kp), "rent_lamports": test_sol_fund,
                "recoverable": True, "status": "open",
            })
    save_json_atomic(c.ledger_path, ledger)

    # 3. Derive addresses, initialise SPL and SOL pools (AS2I), register & freeze Registry V1
    addrs = call_helper(args.helper_bin, {
        "action": "derive_addresses",
        "pool_program": c.pool_pk,
        "verifier_program": c.verifier_pk,
        "registry_program": c.registry_pk,
        "spl_mint": c.mint_pk,
    })
    lifecycle_records: dict[str, Any] = {"spl": {}, "sol": {}}

    for label, native, asset_id in (("spl", False, 77), ("sol", True, 1)):
        pinfo = addrs[label]
        init_res = call_helper(args.helper_bin, {
            "action": "build_init_w24",
            "pool_program": c.pool_pk,
            "registry_program": c.registry_pk,
            "payer": c.payer_pk,
            "native": native,
            "spl_mint": c.mint_pk,
            "domain_hex": DOMAIN_HEX,
            "asset_id": asset_id,
            "immutable_deployment": False,
        })
        tx = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], [init_res["instruction"]], cu_limit=300_000)
        total_tx_fees += tx["fee_lamports"]
        mraw = rpc.get_account_bytes(pinfo["master"])
        assert mraw is not None and len(mraw) == 384 and mraw[:4] == b"ASM8", f"{label} master missing or bad magic"
        expected_vab = 0 if native else int(pinfo["vault_authority_bump"])
        assert mraw[4] == 5 and mraw[20] == 5 and mraw[50] == expected_vab, (
            f"{label} master v5 check failed: b4={mraw[4]} b20={mraw[20]} b50={mraw[50]} exp={expected_vab}"
        )
        lifecycle_records[label]["as2i"] = {
            "signature": tx["signature"], "cu": tx["cu_consumed"], "slot": tx["slot"],
            "master_version_offset_4": mraw[4], "master_version_offset_20": mraw[20],
            "vault_authority_bump_offset_50": mraw[50],
        }
        log(f"AS2I {label.upper()} OK: master={pinfo['master']} v5(b4={mraw[4]},b20={mraw[20]},b50={mraw[50]}) CU={tx['cu_consumed']} sig={tx['signature']}")

        for lname, laddr in ((f"{label}_master", pinfo["master"]), (f"{label}_vault", pinfo["vault"])):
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

        reg_req = {
            "action": "build_registry_v1",
            "registry_program": c.registry_pk,
            "verifier_program": c.verifier_pk,
            "master": pinfo["master"],
            "authority": c.reg_auth_pk,
            "payer": c.payer_pk,
            "min_delay_slots": 1,
        }
        r_init_req = call_helper(args.helper_bin, {**reg_req, "activation_slot": 1})
        r1 = send_tx_v1(rpc, args.helper_bin, [c.payer_kp, c.reg_auth_kp], [r_init_req["init_ix"]], cu_limit=200_000)
        total_tx_fees += r1["fee_lamports"]
        cur_slot = rpc.get_slot("confirmed")
        act_slot = cur_slot + (12 if c.is_loopback else 30)
        r_req = call_helper(args.helper_bin, {**reg_req, "activation_slot": act_slot})
        r2 = send_tx_v1(rpc, args.helper_bin, [c.payer_kp, c.reg_auth_kp], [r_req["schedule_ix"]], cu_limit=200_000)
        total_tx_fees += r2["fee_lamports"]
        log(f"Waiting for Registry V1 activation slot {act_slot + 1} (current={cur_slot})...")
        wait_for_slot(rpc, act_slot + 1, poll_s=0.5 if c.is_loopback else 2.0)
        r3 = send_tx_v1(rpc, args.helper_bin, [c.payer_kp, c.reg_auth_kp], [r_req["activate_ix"]], cu_limit=200_000)
        r4 = send_tx_v1(rpc, args.helper_bin, [c.payer_kp, c.reg_auth_kp], [r_req["freeze_ix"]], cu_limit=200_000)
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
        for rname, raddr in ((f"{label}_registry_v1", r_req["registry_pda"]), (f"{label}_entry_v1", r_req["entry_pda"])):
            rinfo = rpc.get_account_info(raddr)
            ledger["accounts"].append({
                "name": rname, "kind": "pda", "address": raddr,
                "rent_lamports": int(rinfo["lamports"]), "recoverable": False, "status": "open",
            })
        save_json_atomic(c.ledger_path, ledger)

    # 4. ops/authorities.py --registry-v1 snapshot + verify against both pools
    authorities_reports: dict[str, Any] = {}
    for label in ("spl", "sol"):
        pinfo = addrs[label]
        snap_path = c.out_dir / f"authorities_{label}.json"
        auth_cmd = [
            sys.executable, str(c.ops_dir / "authorities.py"),
            "--rpc-url", args.rpc_url,
            "--commitment", "confirmed",
            "--registry-v1",
            "--allow-upgradeable",
            "--pool-program", c.pool_pk,
            "--verifier-program", c.verifier_pk,
            "--registry-program", c.registry_pk,
            "--upload-program", c.upload_pk,
            "--master", pinfo["master"],
            "--registry-account", pinfo["registry_v1"],
            "--entry-account", pinfo["entry_v1"],
            "--expected-hashes", str(c.hashes_path),
            "--require-pool-authority", c.payer_pk,
            "--require-all-upgrade-authority", c.payer_pk,
        ]
        run_cmd([*auth_cmd, "--write-snapshot", str(snap_path)])
        run_cmd([*auth_cmd, "--snapshot", str(snap_path)])
        authorities_reports[label] = json.loads(snap_path.read_text())
        log(f"authorities.py --registry-v1 {label.upper()} snapshot + verify PASS")

    # 5. Deposits (8 per pool: lanes 0..3 hold spendable 50-unit notes, lanes 4..7 1-unit provisioning notes)
    pool_notes: dict[str, list[dict[str, Any]]] = {"spl": [], "sol": []}
    pool_lane_commits: dict[str, list[list[str]]] = {"spl": [[] for _ in range(8)], "sol": [[] for _ in range(8)]}
    pool_checkpoints: dict[str, dict[str, Any]] = {}
    for label, native, asset_id in (("spl", False, 77), ("sol", True, 1)):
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
                "pool_program": c.pool_pk,
                "payer": c.payer_pk,
                "native": native,
                "asset_id": asset_id,
                "lane_id": lane_id,
                "note_seed": base_seed + lane_id + 1,
                "amount": amount,
                "encrypted_payload_hex": payload_hex,
                "lane_leaf_counts": lane_counts,
            }
            if not native:
                req["spl_mint"] = c.mint_pk
                req["source_token_account"] = c.spl_src_pk
                req["depositor_authority"] = c.spl_src_owner_pk
            dep_out = call_helper(args.helper_bin, req)
            signers = [c.payer_kp] if native else [c.payer_kp, c.spl_src_owner_kp]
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
        lifecycle_records[label]["as2d"] = {"count": 8, "peak_cu": max(dep_cus), "cus": dep_cus, "signatures": dep_sigs}
        log(f"AS2D v2 {label.upper()} x8 OK (peak CU={max(dep_cus)})")

        ckpt_out = call_helper(args.helper_bin, {
            "action": "build_checkpoint_w24",
            "pool_program": c.pool_pk,
            "master": pinfo["master"],
            "payer": c.payer_pk,
            "next_checkpoint_sequence": 0,
        })
        tx = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], [ckpt_out["instruction"]], cu_limit=500_000)
        total_tx_fees += tx["fee_lamports"]
        ckpt_info = rpc.get_account_info(ckpt_out["checkpoint"])
        ckpt_raw = base64.b64decode(ckpt_info["data"][0], validate=True)
        pool_checkpoints[label] = {"address": ckpt_out["checkpoint"], "raw_hex": ckpt_raw.hex()}
        ledger["accounts"].append({
            "name": f"{label}_checkpoint_0", "kind": "pda", "address": ckpt_out["checkpoint"],
            "rent_lamports": int(ckpt_info["lamports"]), "recoverable": False, "status": "open",
        })
        lifecycle_records[label]["as2c"] = {"signature": tx["signature"], "cu": tx["cu_consumed"], "checkpoint": ckpt_out["checkpoint"]}
        log(f"AS2C {label.upper()} checkpoint 0 OK: CU={tx['cu_consumed']} sig={tx['signature']}")
        save_json_atomic(c.ledger_path, ledger)

    # 5b. Extra 11 SPL notes for V2-PIN-8 NKSPLIT single-check circuit negatives (modes 1..=11) + checkpoint 1
    spl_nkneg_notes: list[dict[str, Any]] = []
    spl_nkneg_commits = [list(x) for x in pool_lane_commits["spl"]]
    spl_ckpt1: dict[str, Any] = {}
    if not args.skip_nksplit_11:
        lane_counts_neg = [len(x) for x in spl_nkneg_commits]
        for m in range(1, 12):
            lid = m % 8
            dep_out = call_helper(args.helper_bin, {
                "action": "build_deposit_w24",
                "pool_program": c.pool_pk, "payer": c.payer_pk, "native": False,
                "asset_id": 77, "lane_id": lid, "note_seed": 0x30000000 + m, "amount": 50,
                "encrypted_payload_hex": "", "lane_leaf_counts": lane_counts_neg,
                "spl_mint": c.mint_pk, "source_token_account": c.spl_src_pk,
                "depositor_authority": c.spl_src_owner_pk, "neg_mode": m,
            })
            tx = send_tx_v1(rpc, args.helper_bin, [c.payer_kp, c.spl_src_owner_kp], [dep_out["instruction"]], cu_limit=900_000)
            total_tx_fees += tx["fee_lamports"]
            lane_counts_neg[lid] += 1
            spl_nkneg_commits[lid].append(dep_out["note"]["commitment_hex"])
            spl_nkneg_notes.append(dep_out["note"])
        ckpt1_out = call_helper(args.helper_bin, {
            "action": "build_checkpoint_w24", "pool_program": c.pool_pk,
            "master": addrs["spl"]["master"], "payer": c.payer_pk, "next_checkpoint_sequence": 1,
        })
        tx1 = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], [ckpt1_out["instruction"]], cu_limit=500_000)
        total_tx_fees += tx1["fee_lamports"]
        ckpt1_info = rpc.get_account_info(ckpt1_out["checkpoint"])
        ckpt1_raw = base64.b64decode(ckpt1_info["data"][0], validate=True)
        spl_ckpt1 = {"address": ckpt1_out["checkpoint"], "raw_hex": ckpt1_raw.hex()}
        ledger["accounts"].append({
            "name": "spl_checkpoint_1", "kind": "pda", "address": ckpt1_out["checkpoint"],
            "rent_lamports": int(ckpt1_info["lamports"]), "recoverable": False, "status": "open",
        })
        log(f"AS2D x11 (NKSPLIT modes 1..11) + AS2C SPL checkpoint 1 OK: CU={tx1['cu_consumed']} sig={tx1['signature']}")
        save_json_atomic(c.ledger_path, ledger)

    state = {
        "spl_nkneg_notes": spl_nkneg_notes,
        "spl_nkneg_commits": spl_nkneg_commits,
        "spl_ckpt1": spl_ckpt1,
        "start_bal": start_bal,
        "bal_after_deploy": bal_after_deploy,
        "total_tx_fees": total_tx_fees,
        "addrs": addrs,
        "lifecycle_records": lifecycle_records,
        "authorities_reports": authorities_reports,
        "pool_notes": pool_notes,
        "pool_lane_commits": pool_lane_commits,
        "pool_checkpoints": pool_checkpoints,
    }
    save_json_atomic(c.state_path, state)
    log(f"Setup phase complete; state saved to {c.state_path.name}")
    return state


def matrix_phase(c: Ctx, state: dict[str, Any]) -> None:
    args, rpc = c.args, c.rpc
    addrs = state["addrs"]
    lifecycle_records = state["lifecycle_records"]
    authorities_reports = state["authorities_reports"]
    pool_notes = state["pool_notes"]
    pool_lane_commits = state["pool_lane_commits"]
    pool_checkpoints = state["pool_checkpoints"]
    start_bal = state["start_bal"]
    bal_after_deploy = state["bal_after_deploy"]
    total_tx_fees = state["total_tx_fees"]
    ledger = json.loads(c.ledger_path.read_text())
    manifest = json.loads(c.manifest_path.read_text())
    cache_dir = c.cache_dir

    litesvm_ref: dict[str, int] = {}
    if args.litesvm_matrix_json and args.litesvm_matrix_json.exists():
        for row in json.loads(args.litesvm_matrix_json.read_text()).get("cases", []):
            litesvm_ref[row["case"]] = int(row["transaction_cu"])

    proof_rent = rpc.get_rent_min(UPLOAD_HEADER_PLUS_PROOF_STAGING_BYTES)
    vcheck_rent = rpc.get_rent_min(VCHECK_BYTES)

    # (case, pool, native, asset_id, withdrawal, fee, amount, note_index, expiry mode)
    cases = [
        ("SPL-transfer-fee0", "spl", False, 77, False, 0, 10, 0, "expired_first"),
        ("SPL-transfer-fee37", "spl", False, 77, False, 37, 10, 1, "normal"),
        ("SPL-withdrawal-fee0", "spl", False, 77, True, 0, 10, 2, "boundary"),
        ("SPL-withdrawal-fee37", "spl", False, 77, True, 37, 10, 3, "normal"),
        ("SOL-transfer-fee0", "sol", True, 1, False, 0, 10, 0, "boundary"),
        ("SOL-transfer-fee37", "sol", True, 1, False, 37, 10, 1, "normal"),
        ("SOL-withdrawal-fee0", "sol", True, 1, True, 0, 10, 2, "expired_first"),
        ("SOL-withdrawal-fee37", "sol", True, 1, True, 37, 10, 3, "normal"),
    ]

    matrix_results: list[dict[str, Any]] = []
    negative_results: list[dict[str, Any]] = []
    expiry_results: list[dict[str, Any]] = []
    retired_results: list[dict[str, Any]] = []
    split_key_negatives: list[dict[str, Any]] = []
    fees = {"n": total_tx_fees}

    def add_fee(tx: dict[str, Any]) -> None:
        fees["n"] += tx["fee_lamports"]

    def stage(idx: int, case_name: str, label: str, native: bool, asset_id: int, withdrawal: bool, fee: int,
              pay_amount: int, note_idx: int, expiry_slot: int, tag: str,
              neg_mode: int = 0, note_override: dict[str, Any] | None = None,
              ckpt_override: dict[str, Any] | None = None, commits_override: list[list[str]] | None = None) -> dict[str, Any]:
        pinfo = addrs[label]
        dest_pk = c.sol_dest_pk if native else c.spl_dest_pk
        wrong_pk = c.sol_wrong_pk if native else c.spl_wrong_pk
        payout_pk = c.sol_payout_pk if native else c.spl_payout_pk
        all_lanes_raw = [rpc.get_account_bytes(l["address"]).hex() for l in pinfo["lanes"]]
        prove_req = {
            "action": "prove_payment",
            "pool_program": c.pool_pk, "verifier_program": c.verifier_pk,
            "registry_program": c.registry_pk, "upload_program": c.upload_pk,
            "payer": c.payer_pk, "native": native, "withdrawal": withdrawal, "fee": fee,
            "amount": pay_amount, "asset_id": asset_id, "domain_hex": DOMAIN_HEX,
            "destination": dest_pk, "wrong_destination": wrong_pk, "fee_payout": payout_pk,
            "output_seed": 0x9000 + idx, "stage_tag": tag,
            "proof_rent": proof_rent, "vcheck_rent": vcheck_rent, "proof_cache_dir": str(cache_dir),
            "checkpoint_data_hex": (ckpt_override or pool_checkpoints[label])["raw_hex"],
            "all_lanes_at_ckpt_commitments": commits_override or pool_lane_commits[label],
            "note": note_override or pool_notes[label][note_idx],
            "neg_mode": neg_mode,
            "all_lanes_data_hex": all_lanes_raw,
            "immutable_deployment": False,
            "expiry_slot": expiry_slot,
            "prove_seed_hex": secrets.token_hex(32),
        }
        if not native:
            prove_req["spl_mint"] = c.mint_pk
        log(f"  proving {case_name} [{tag}] expiry_slot={expiry_slot}")
        p_out = call_helper(args.helper_bin, prove_req)
        log(f"  proved {case_name}: proof={p_out['proof_bytes']}B staged={p_out['staged_bytes']}B prove_ms={p_out['prove_ms']} "
            f"output_lane={p_out['output_lane']} writes={len(p_out['upload_write_ixs'])}")
        t0 = time.monotonic()
        cs_tx = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_out["create_staging_ixs"], cu_limit=100_000)
        add_fee(cs_tx)
        upload_rec = {
            "name": f"upload_staging_{tag}", "kind": "upload_staging", "address": p_out["proof_address"],
            "owner": c.upload_pk, "seed": p_out["proof_seed"], "rent_lamports": proof_rent,
            "recoverable": True, "status": "open",
        }
        vcheck_rec = {
            "name": f"vcheck_{tag}", "kind": "verifier_checkpoint", "address": p_out["vcheck_address"],
            "owner": c.verifier_pk, "seed": p_out["vcheck_seed"], "rent_lamports": vcheck_rent,
            "recoverable": True, "status": "open",
        }
        ledger["accounts"].extend([upload_rec, vcheck_rec])
        save_json_atomic(c.ledger_path, ledger)
        write_ixs = p_out["upload_write_ixs"]
        if args.upload_concurrency <= 1:
            for wix in write_ixs:
                add_fee(send_tx_v1(rpc, args.helper_bin, [c.payer_kp], [wix], cu_limit=100_000))
        else:
            def _send_chunk(wix: dict[str, Any]) -> int:
                return send_tx_v1(rpc, args.helper_bin, [c.payer_kp], [wix], cu_limit=100_000)["fee_lamports"]
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.upload_concurrency) as ex:
                for wfee in ex.map(_send_chunk, write_ixs):
                    fees["n"] += wfee
        stage_s = time.monotonic() - t0
        n_tx = 1 + len(write_ixs)
        log(f"  staged {case_name} [{tag}]: {n_tx} txs in {stage_s:.2f}s")
        p_out["_upload_rec"], p_out["_vcheck_rec"] = upload_rec, vcheck_rec
        p_out["_stage_s"], p_out["_stage_txs"] = stage_s, n_tx
        p_out["_protected"] = {
            "master": pinfo["master"], "checkpoint": (ckpt_override or pool_checkpoints[label])["address"],
            "lane": p_out["lane_address"], "page0": p_out["page_address"], "marker": p_out["marker_address"],
            "vault": pinfo["vault"], "dest": dest_pk, "wrong_dest": wrong_pk, "payout": payout_pk,
        }
        p_out["_expiry_slot"] = expiry_slot
        return p_out

    def close_staging(p_out: dict[str, Any]) -> None:
        cp_tx = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_out["close_staging_ixs"], cu_limit=100_000)
        add_fee(cp_tx)
        for rec, rent in ((p_out["_upload_rec"], proof_rent), (p_out["_vcheck_rec"], vcheck_rent)):
            rec["status"] = "closed"
            rec["lamports_recovered"] = rent
            rec["close_signature"] = cp_tx["signature"]
        save_json_atomic(c.ledger_path, ledger)

    def wait_slot_after(target: int) -> int:
        while True:
            s = rpc.get_slot("confirmed")
            if s > target:
                return s
            time.sleep(0.3)

    def wait_slot_at_least(target: int) -> int:
        while True:
            s = rpc.get_slot("confirmed")
            if s >= target:
                return s
            time.sleep(0.25)

    def tampered_settle(p_out: dict[str, Any]) -> list[dict[str, Any]]:
        carrier, pool_ix = p_out["settle_ixs"]
        data = bytearray(bytes.fromhex(pool_ix["data_hex"]))
        e = p_out["_expiry_slot"]
        assert int.from_bytes(data[EXPIRY_OFFSET_IN_ASQ2:EXPIRY_OFFSET_IN_ASQ2 + 4], "little") == e, "expiry offset mismatch"
        data[EXPIRY_OFFSET_IN_ASQ2:EXPIRY_OFFSET_IN_ASQ2 + 4] = (e + 1).to_bytes(4, "little")
        return [carrier, {**pool_ix, "data_hex": bytes(data).hex()}]

    def retired_negatives(p_out: dict[str, Any], label: str, native: bool, asset_id: int) -> None:
        """Seven retired width-8 instruction negatives, each with skipPreflight and a byte-exact state check."""
        pinfo = addrs[label]
        protected = dict(p_out["_protected"])
        def run(name: str, ixs: list[dict[str, Any]], signers: list[Path] | None = None) -> None:
            before = snapshot_accounts(rpc, protected)
            r = send_tx_v1(rpc, args.helper_bin, signers or [c.payer_kp], ixs, cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
            add_fee(r)
            after = snapshot_accounts(rpc, protected)
            assert after == before, f"{name} mutated a protected account"
            assert err_has_text(r["err"], "InvalidInstructionData"), f"{name}: unexpected error {r['err']}"
            retired_results.append({
                "name": name, "pool": label.upper(), "signature": r["signature"], "slot": r["slot"],
                "cu_consumed": r["cu_consumed"], "err": r["err"], "state_unchanged": True,
            })
            log(f"  NEG {name} rejected: CU={r['cu_consumed']} err={r['err']} sig={r['signature']}")
        def with_magic(ix: dict[str, Any], magic: bytes) -> dict[str, Any]:
            d = bytes.fromhex(ix["data_hex"])
            return {**ix, "data_hex": (magic + d[4:]).hex()}
        carrier, pool_ix = p_out["settle_ixs"]
        run("retired_pool_ASQ8", [carrier, with_magic(pool_ix, b"ASQ8")])
        init_ix = call_helper(args.helper_bin, {
            "action": "build_init_w24", "pool_program": c.pool_pk, "registry_program": c.registry_pk, "payer": c.payer_pk,
            "native": native, "spl_mint": c.mint_pk, "domain_hex": DOMAIN_HEX, "asset_id": asset_id, "immutable_deployment": False,
        })["instruction"]
        run("retired_pool_AS8I", [with_magic(init_ix, b"AS8I")])
        ck_ix = call_helper(args.helper_bin, {
            "action": "build_checkpoint_w24", "pool_program": c.pool_pk, "master": pinfo["master"],
            "payer": c.payer_pk, "next_checkpoint_sequence": 1,
        })["instruction"]
        run("retired_pool_AS8C", [with_magic(ck_ix, b"AS8C")])
        dep_req = {
            "action": "build_deposit_w24", "pool_program": c.pool_pk, "payer": c.payer_pk, "native": native,
            "asset_id": asset_id, "lane_id": 0, "note_seed": 0x7e7e0001, "amount": 1, "encrypted_payload_hex": "",
            "lane_leaf_counts": [1] * 8,
        }
        if not native:
            dep_req.update({"spl_mint": c.mint_pk, "source_token_account": c.spl_src_pk, "depositor_authority": c.spl_src_owner_pk})
        dep_ix = call_helper(args.helper_bin, dep_req)["instruction"]
        run("retired_pool_AS8D", [with_magic(dep_ix, b"AS8D")], [c.payer_kp] if native else [c.payer_kp, c.spl_src_owner_kp])
        for name, data in (("retired_verifier_stage1_3_10", bytes([3, 10])), ("retired_verifier_stage1_3_11", bytes([3, 11])),
                           ("retired_verifier_ASQ8", b"ASQ8" + bytes(429 - 4))):
            run(name, [{
                "program": c.verifier_pk,
                "accounts": [[p_out["proof_address"], False, False], [p_out["vcheck_address"], False, False], [pinfo["master"], False, False]],
                "data_hex": data.hex(),
            }])

    for idx, (case_name, label, native, asset_id, withdrawal, fee, pay_amount, note_idx, mode) in enumerate(cases):
        pinfo = addrs[label]
        dest_pk = c.sol_dest_pk if native else c.spl_dest_pk
        wrong_pk = c.sol_wrong_pk if native else c.spl_wrong_pk
        payout_pk = c.sol_payout_pk if native else c.spl_payout_pk
        vault_pk = pinfo["vault"]
        log(f"[{idx + 1}/8] {case_name} (mode {mode})")

        def _bal(pk: str, native=native) -> int:
            return rpc.get_balance(pk) if native else rpc.get_token_balance(pk)

        # --- expiry-test payments ------------------------------------------------------------------------
        if mode == "expired_first":
            e = rpc.get_slot("confirmed") + args.short_window
            p_x = stage(idx, case_name, label, native, asset_id, withdrawal, fee, pay_amount, note_idx, e, f"d8{idx}x")
            s_now = wait_slot_after(e)
            before = snapshot_accounts(rpc, p_x["_protected"])
            r = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_x["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
            add_fee(r)
            after = snapshot_accounts(rpc, p_x["_protected"])
            assert after == before, f"{case_name} expired attempt mutated a protected account"
            assert err_has_custom(r["err"], EXPIRED_CODE), f"{case_name}: expected PaymentExpired, got {r['err']}"
            assert not any("invoke [2]" in l and c.verifier_pk in l for l in r["logs"]), f"{case_name}: verifier CPI ran for an expired payment"
            expiry_results.append({
                "case": case_name, "kind": "expired", "expiry_slot": e, "tx_slot": r["slot"], "slots_past_expiry": r["slot"] - e,
                "signature": r["signature"], "cu_consumed": r["cu_consumed"], "err": r["err"], "state_unchanged": True,
                "verifier_cpi_invoked": False,
            })
            log(f"  EXPIRED rejected with PaymentExpired: expiry={e} tx_slot={r['slot']} CU={r['cu_consumed']} sig={r['signature']}")
            close_staging(p_x)

        settle: dict[str, Any] | None = None
        p_out: dict[str, Any] | None = None
        window_used = None
        boundary_log: list[dict[str, Any]] = []
        if mode == "boundary":
            for k in range(args.boundary_attempts):
                e = rpc.get_slot("confirmed") + args.boundary_window
                p_b = stage(idx, case_name, label, native, asset_id, withdrawal, fee, pay_amount, note_idx, e, f"d8{idx}b{k}")
                s_before = wait_slot_at_least(e - args.boundary_lead)
                v0, d0, pp0 = _bal(vault_pk), _bal(dest_pk), _bal(payout_pk)
                r = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_b["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, either=True)
                add_fee(r)
                entry = {"attempt": k, "expiry_slot": e, "sent_at_confirmed_slot": s_before, "tx_slot": r["slot"],
                         "slots_before_expiry": e - r["slot"], "signature": r["signature"], "cu_consumed": r["cu_consumed"],
                         "err": r["err"], "accepted": r["err"] is None}
                boundary_log.append(entry)
                if r["err"] is None:
                    settle, p_out, window_used = r, p_b, e
                    p_out["_pre"] = (v0, d0, pp0)
                    log(f"  BOUNDARY attempt {k}: accepted at slot {r['slot']} (expiry {e}, gap {e - r['slot']}) CU={r['cu_consumed']}")
                    break
                assert err_has_custom(r["err"], EXPIRED_CODE), f"{case_name}: boundary attempt failed for another reason: {r['err']}"
                log(f"  BOUNDARY attempt {k}: PaymentExpired at slot {r['slot']} (expiry {e}); retrying")
                close_staging(p_b)
            expiry_results.append({"case": case_name, "kind": "boundary_targeted", "attempts": boundary_log})

        if settle is None:
            e = rpc.get_slot("confirmed") + args.expiry_window
            p_out = stage(idx, case_name, label, native, asset_id, withdrawal, fee, pay_amount, note_idx, e, f"d8{idx}")
            window_used = e
            if withdrawal and fee == 37:
                protected = p_out["_protected"]
                snap_before = snapshot_accounts(rpc, protected)
                neg_wd = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_out["wrong_dest_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
                add_fee(neg_wd)
                assert snapshot_accounts(rpc, protected) == snap_before, f"{case_name} wrong_dest mutated protected account!"
                negative_results.append({"case": case_name, "kind": "wrong_destination", "signature": neg_wd["signature"],
                                         "slot": neg_wd["slot"], "cu_consumed": neg_wd["cu_consumed"], "err": neg_wd["err"], "state_unchanged": True})
                log(f"  NEG wrong_destination rejected: CU={neg_wd['cu_consumed']} err={neg_wd['err']} sig={neg_wd['signature']}")

                tam = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], tampered_settle(p_out), cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
                add_fee(tam)
                assert snapshot_accounts(rpc, protected) == snap_before, f"{case_name} tampered_expiry mutated protected account!"
                assert not err_has_custom(tam["err"], EXPIRED_CODE), f"{case_name}: tampered expiry reported as expired: {tam['err']}"
                negative_results.append({"case": case_name, "kind": "tampered_expiry", "signature": tam["signature"],
                                         "slot": tam["slot"], "cu_consumed": tam["cu_consumed"], "err": tam["err"], "state_unchanged": True})
                log(f"  NEG tampered_expiry rejected: CU={tam['cu_consumed']} err={tam['err']} sig={tam['signature']}")

                flip_tx = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], [p_out["flip_proof_ix"]], cu_limit=50_000)
                add_fee(flip_tx)
                snap_before = snapshot_accounts(rpc, protected)
                neg_ap = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
                add_fee(neg_ap)
                assert snapshot_accounts(rpc, protected) == snap_before, f"{case_name} altered_proof mutated protected account!"
                add_fee(send_tx_v1(rpc, args.helper_bin, [c.payer_kp], [p_out["restore_proof_ix"]], cu_limit=50_000))
                negative_results.append({"case": case_name, "kind": "altered_proof", "signature": neg_ap["signature"],
                                         "slot": neg_ap["slot"], "cu_consumed": neg_ap["cu_consumed"], "err": neg_ap["err"], "state_unchanged": True})
                log(f"  NEG altered_proof rejected: CU={neg_ap['cu_consumed']} err={neg_ap['err']} sig={neg_ap['signature']}")
                # V2-PIN-8 viewing-key-only spend attempt (mode 12): attacker has (nk, ak) from aspisfvk2:,
                # guesses wrong sk', stages forged proof against the REAL deposited note, verifier MUST reject!
                e_vk = rpc.get_slot("confirmed") + args.expiry_window
                p_vk = stage(idx, case_name, label, native, asset_id, withdrawal, fee, pay_amount, note_idx, e_vk, f"d8vk{idx}", neg_mode=12)
                snap_vk = snapshot_accounts(rpc, p_vk["_protected"])
                r_vk = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_vk["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
                add_fee(r_vk)
                assert snapshot_accounts(rpc, p_vk["_protected"]) == snap_vk, f"{case_name} viewing_key_only_wrong_sk mutated state!"
                assert err_has_text(r_vk["err"], "InvalidInstructionData"), f"viewing_key_only_wrong_sk unexpected err: {r_vk['err']}"
                assert any(c.verifier_pk in l and "invoke [2]" in l for l in r_vk["logs"]), "must reach verifier CPI"
                split_key_negatives.append({
                    "name": f"viewing_key_only_wrong_sk_{label}", "mode": 12, "pool": label.upper(),
                    "case": case_name, "signature": r_vk["signature"], "slot": r_vk["slot"],
                    "cu_consumed": r_vk["cu_consumed"], "err": r_vk["err"], "state_unchanged": True,
                })
                log(f"  NEG viewing_key_only_wrong_sk_{label} rejected by verifier: CU={r_vk['cu_consumed']} err={r_vk['err']} sig={r_vk['signature']}")
                close_staging(p_vk)

                if case_name == "SOL-withdrawal-fee37":
                    retired_negatives(p_out, "sol", True, 1)
                if case_name == "SPL-withdrawal-fee37":
                    retired_negatives(p_out, "spl", False, 77)
            p_out["_pre"] = (_bal(vault_pk), _bal(dest_pk), _bal(payout_pk))
            settle = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT)
            add_fee(settle)

        assert p_out is not None and settle is not None
        protected = p_out["_protected"]
        cu_used = settle["cu_consumed"]
        assert cu_used <= SETTLE_CU_LIMIT, f"{case_name} CU {cu_used} > {SETTLE_CU_LIMIT}"
        ret_data = settle["return_data"]
        ret_sha = hashlib.sha256(ret_data).hexdigest()
        assert len(ret_data) == 888 and ret_sha == p_out["expected_return_data_sha256"], f"{case_name} return data mismatch"
        v0, d0, pp0 = p_out["_pre"]
        v1, d1, pp1 = _bal(vault_pk), _bal(dest_pk), _bal(payout_pk)
        unit = 1_000_000 if native else 1_000
        exp_out = (pay_amount if withdrawal else 0) * unit
        exp_fee = fee * unit
        assert (v0 - v1) == exp_out + exp_fee, f"{case_name} vault delta {v0 - v1} != {exp_out + exp_fee}"
        assert (d1 - d0) == exp_out, f"{case_name} dest delta {d1 - d0} != {exp_out}"
        assert (pp1 - pp0) == exp_fee, f"{case_name} payout delta {pp1 - pp0} != {exp_fee}"
        marker_info = rpc.get_account_info(p_out["marker_address"])
        assert marker_info is not None
        marker_raw = base64.b64decode(marker_info["data"][0], validate=True)
        assert len(marker_raw) == 48 and marker_raw[:8] == b"ASNF24V1"
        ledger["accounts"].append({
            "name": f"{label}_marker_{case_name}", "kind": "pda", "address": p_out["marker_address"],
            "rent_lamports": int(marker_info["lamports"]), "recoverable": False, "status": "open",
        })
        snap_before = snapshot_accounts(rpc, protected)
        neg_rep = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT - 1, expect_fail=True)
        add_fee(neg_rep)
        assert snapshot_accounts(rpc, protected) == snap_before, f"{case_name} replay mutated protected account!"
        # A replay of a payment settled at the expiry boundary is rejected by the expiry check, which runs before the
        # nullifier marker check once the clock has passed the expiry slot; record which check fired.
        rep_kind = "replay_after_expiry" if err_has_custom(neg_rep["err"], EXPIRED_CODE) else "replay"
        assert rep_kind == "replay_after_expiry" or err_has_custom(neg_rep["err"], REPLAY_CODE), f"{case_name}: replay error {neg_rep['err']}"
        negative_results.append({"case": case_name, "kind": rep_kind, "signature": neg_rep["signature"], "slot": neg_rep["slot"],
                                 "cu_consumed": neg_rep["cu_consumed"], "err": neg_rep["err"], "state_unchanged": True})
        log(f"  NEG replay rejected: CU={neg_rep['cu_consumed']} err={neg_rep['err']} sig={neg_rep['signature']}")
        close_staging(p_out)
        lsvm_cu = litesvm_ref.get(case_name)
        matrix_results.append({
            "case": case_name, "asset": label.upper(), "operation": "withdrawal" if withdrawal else "transfer",
            "fee": fee, "amount": pay_amount, "proof_bytes": p_out["proof_bytes"], "staged_bytes": p_out["staged_bytes"],
            "proof_sha256": p_out["proof_sha256"], "prove_ms": p_out["prove_ms"],
            "staging_tx_count": p_out["_stage_txs"], "staging_seconds": round(p_out["_stage_s"], 3),
            "settle_tx_bytes": settle["wire_bytes"], "signature": settle["signature"], "slot": settle["slot"],
            "expiry_slot": window_used, "slots_before_expiry": window_used - settle["slot"], "expiry_mode": mode,
            "cu_consumed": cu_used, "cu_limit": SETTLE_CU_LIMIT, "headroom_below_1300000": 1_300_000 - cu_used,
            "litesvm_cu": lsvm_cu, "delta_vs_litesvm": (cu_used - lsvm_cu) if lsvm_cu is not None else None,
            "return_data_bytes": len(ret_data), "return_data_sha256": ret_sha,
            "marker_address": p_out["marker_address"], "marker_bytes": len(marker_raw),
            "output_lane": p_out["output_lane"], "replay_rejected": True,
        })
        log(f"[{idx + 1}/8] SETTLED {case_name}: CU={cu_used} headroom={1_300_000 - cu_used} litesvm={lsvm_cu} "
            f"slots_before_expiry={window_used - settle['slot']} sig={settle['signature']}")
        save_json_atomic(c.out_dir / "matrix_progress.json", {"matrix": matrix_results, "negatives": negative_results,
                                                              "expiry": expiry_results, "retired": retired_results})

    # 6b. All 11 NKSPLIT single-check circuit negatives (modes 1..=11) on live devnet (SPL withdrawal fee-37)
    nk_mode_names = {
        1: "link139_forged_ak",
        2: "link5_forged_nk",
        3: "link4_forged_owner",
        4: "block3_auth_domain",
        5: "block3_auth_len",
        6: "block3_zero_init",
        7: "block3_zero_absorb",
        8: "block0_owner_tweak",
        9: "block0_zero_init_0_9",
        10: "block0_zero_init_20_22",
        11: "block0_zero_absorb",
    }
    spl_nkneg_notes = state.get("spl_nkneg_notes") or []
    if spl_nkneg_notes and not args.skip_nksplit_11:
        log("Running 11 NKSPLIT single-check split-key circuit negatives on devnet (SPL withdrawal fee-37)...")
        for m, neg_note in enumerate(spl_nkneg_notes, start=1):
            e_m = rpc.get_slot("confirmed") + args.expiry_window
            p_m = stage(
                100 + m, f"nksplit_mode_{m}_{nk_mode_names[m]}", "spl", False, 77, True, 37, 10, 0, e_m,
                f"d9nk{m}", neg_mode=m, note_override=neg_note,
                ckpt_override=state["spl_ckpt1"], commits_override=state["spl_nkneg_commits"],
            )
            snap_m = snapshot_accounts(rpc, p_m["_protected"])
            r_m = send_tx_v1(rpc, args.helper_bin, [c.payer_kp], p_m["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
            add_fee(r_m)
            assert snapshot_accounts(rpc, p_m["_protected"]) == snap_m, f"nksplit mode {m} mutated state!"
            assert err_has_text(r_m["err"], "InvalidInstructionData"), f"nksplit mode {m} err: {r_m['err']}"
            assert any(c.verifier_pk in l and "invoke [2]" in l for l in r_m["logs"]), f"nksplit mode {m} did not reach verifier CPI"
            split_key_negatives.append({
                "name": f"nksplit_mode_{m}_{nk_mode_names[m]}", "mode": m, "pool": "SPL",
                "case": "SPL-withdrawal-fee37", "signature": r_m["signature"], "slot": r_m["slot"],
                "cu_consumed": r_m["cu_consumed"], "err": r_m["err"], "state_unchanged": True,
            })
            log(f"  NEG nksplit mode {m} ({nk_mode_names[m]}) rejected by verifier: CU={r_m['cu_consumed']} sig={r_m['signature']}")
            close_staging(p_m)
        save_json_atomic(c.out_dir / "matrix_progress.json", {"matrix": matrix_results, "negatives": negative_results,
            "expiry": expiry_results, "retired": retired_results, "split_key_negatives": split_key_negatives})

    # 7. ops/recover.py (WITHOUT --close-programs so programs/pools/vaults stay deployed)
    bal_before_recovery = rpc.get_balance(c.payer_pk)
    rec_cmd = [
        sys.executable, str(c.ops_dir / "recover.py"),
        "--rpc-url", args.rpc_url, "--authority-keypair", str(c.payer_kp),
        "--helper-bin", str(args.helper_bin), "--agave-bin", str(args.agave_bin), "--ledger", str(c.ledger_path),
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

    bal_after_recovery = rpc.get_balance(c.payer_pk)
    ledger_final = json.loads(c.ledger_path.read_text())
    sol_vault_final = rpc.get_balance(addrs["sol"]["vault"])
    sol_vault_rent = next(a["rent_lamports"] for a in ledger_final["accounts"] if a["name"] == "sol_vault")
    sol_vault_principal = sol_vault_final - sol_vault_rent
    open_prog_rent = sum(int(p["program_rent_lamports"]) + int(p["programdata_rent_lamports"]) for p in ledger_final["programs"])
    unrec_pda_rent = sum(int(a["rent_lamports"]) for a in ledger_final["accounts"] if not a.get("recoverable"))
    net_spent = start_bal - bal_after_recovery
    reconciled_fees = net_spent - open_prog_rent - unrec_pda_rent - sol_vault_principal
    mp = manifest["programs"]
    evidence = {
        "cluster": "devnet" if c.genesis == DEVNET_GENESIS else "local_solana_test_validator",
        "genesis_hash": c.genesis,
        "solana_core": c.version_info.get("solana-core"),
        "rpc_url": "private-devnet-rpc" if c.genesis == DEVNET_GENESIS else "http://127.0.0.1",
        "payer": c.payer_pk,
        "registry_governance": c.reg_auth_pk,
        "programs": {
            "aspis_pool": {"program_id": c.pool_pk, "programdata_address": mp["aspis_pool"]["programdata_address"],
                           "elf_bytes": mp["aspis_pool"]["elf_bytes"], "elf_sha256": c.pool_sha,
                           "upgrade_authority": mp["aspis_pool"]["upgrade_authority"]},
            "aspis_r1_cost_probe_program": {"program_id": c.verifier_pk, "programdata_address": mp["aspis_r1_cost_probe_program"]["programdata_address"],
                                            "elf_bytes": mp["aspis_r1_cost_probe_program"]["elf_bytes"], "elf_sha256_id_bound": c.verifier_sha,
                                            "upgrade_authority": mp["aspis_r1_cost_probe_program"]["upgrade_authority"]},
            "aspis_registry": {"program_id": c.registry_pk, "programdata_address": mp["aspis_registry"]["programdata_address"],
                               "elf_bytes": mp["aspis_registry"]["elf_bytes"], "elf_sha256": c.registry_sha,
                               "upgrade_authority": mp["aspis_registry"]["upgrade_authority"]},
            "aspis_upload": {"program_id": c.upload_pk, "programdata_address": mp["aspis_upload"]["programdata_address"],
                             "elf_bytes": mp["aspis_upload"]["elf_bytes"], "elf_sha256": c.upload_sha,
                             "upgrade_authority": mp["aspis_upload"]["upgrade_authority"]},
        },
        "pools": {
            "spl": {"mint": c.mint_pk, "master": addrs["spl"]["master"], "vault": addrs["spl"]["vault"],
                    "vault_authority": addrs["spl"]["vault_authority"],
                    "vault_authority_bump": addrs["spl"]["vault_authority_bump"],
                    "master_version_offset_4": lifecycle_records["spl"]["as2i"]["master_version_offset_4"],
                    "master_version_offset_20": lifecycle_records["spl"]["as2i"]["master_version_offset_20"],
                    "vault_authority_bump_offset_50": lifecycle_records["spl"]["as2i"]["vault_authority_bump_offset_50"],
                    "registry_v1": addrs["spl"]["registry_v1"], "entry_v1": addrs["spl"]["entry_v1"],
                    "checkpoint_0": pool_checkpoints["spl"]["address"]},
            "sol": {"master": addrs["sol"]["master"], "vault": addrs["sol"]["vault"],
                    "master_version_offset_4": lifecycle_records["sol"]["as2i"]["master_version_offset_4"],
                    "master_version_offset_20": lifecycle_records["sol"]["as2i"]["master_version_offset_20"],
                    "vault_authority_bump_offset_50": lifecycle_records["sol"]["as2i"]["vault_authority_bump_offset_50"],
                    "registry_v1": addrs["sol"]["registry_v1"], "entry_v1": addrs["sol"]["entry_v1"],
                    "checkpoint_0": pool_checkpoints["sol"]["address"]},
        },
        "lifecycle": lifecycle_records,
        "matrix": matrix_results,
        "negatives": negative_results,
        "expiry": expiry_results,
        "retired_instruction_negatives": retired_results,
        "split_key_negatives": split_key_negatives,
        "domain_hex": DOMAIN_HEX,
        "authorities": authorities_reports,
        "lamport_ledger": {
            "payer_start": start_bal, "payer_after_deploy": bal_after_deploy,
            "payer_before_recovery": bal_before_recovery, "payer_after_recovery": bal_after_recovery,
            "recovered_by_recover_py": bal_after_recovery - bal_before_recovery,
            "open_upgradeable_programs_rent": open_prog_rent, "unrecoverable_pdas_and_mint_rent": unrec_pda_rent,
            "sol_vault_rent_only": sol_vault_rent, "sol_vault_unwithdrawn_principal": sol_vault_principal,
            "total_net_spent": net_spent, "tracked_tx_fees_estimate": fees["n"], "reconciled_total_tx_fees": reconciled_fees,
            "open_buffers_remaining": ledger_final["recovery"]["open_buffers_remaining"],
            "recovery_summary": ledger_final["recovery"]["summary_lamports"],
            "per_program": [
                {"name": p["name"], "program_id": p["program_id"], "elf_bytes": p["elf_bytes"],
                 "program_rent_lamports": p["program_rent_lamports"], "programdata_rent_lamports": p["programdata_rent_lamports"],
                 "upgrade_authority": p["upgrade_authority"], "status": p["status"]}
                for p in ledger_final["programs"]
            ],
        },
    }
    save_json_atomic(c.out_dir / "devnet9_evidence.json", evidence)
    log(f"COMPLETE: peak_cu={max(r['cu_consumed'] for r in matrix_results)} negatives={len(negative_results)} "
        f"expiry={len(expiry_results)} retired={len(retired_results)} net_spent={net_spent} lamports "
        f"({net_spent / 1e9:.6f} SOL) reconciled_fees={reconciled_fees}")


def main() -> None:
    args = parse_args()
    c = make_ctx(args)
    state: dict[str, Any] | None = None
    if args.phase in ("setup", "all"):
        state = setup_phase(c)
    if args.phase in ("matrix", "all"):
        if state is None:
            state = json.loads(c.state_path.read_text())
        matrix_phase(c, state)


if __name__ == "__main__":
    main()
