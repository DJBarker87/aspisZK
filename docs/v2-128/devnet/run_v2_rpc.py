#!/usr/bin/env python3
"""Real-RPC client for Aspis V2 binary variant F5H-A2T (57,842-byte proofs).

Performs over JSON-RPC everything the LiteSVM harness does in-process:
  1. Deploys fresh, UPGRADEABLE Pool and Verifier programs (fresh program keypairs,
     explicit owned buffers, --upgrade-authority passed by path, NEVER finalised).
     Optionally deploys fresh upgradeable Registry and Upload programs (for localnet)
     or reuses existing ones when --registry-program / --upload-program are passed.
  2. Initialises native SOL and SPL width-24 pools (AS2I), V1 verifier registries
     (Initialize -> ScheduleProfile -> Activate -> Freeze), test SPL mint & token
     accounts, provisions all 8 lanes per pool with width-24 deposits (AS2D), and
     publishes width-24 checkpoints (AS2C).
  3. Runs all eight payments (SOL/SPL x transfer/withdrawal x fee 0/37), each staged
     via parallel aspis-upload writes and settled in ONE TxV1 transaction with
     compute_unit_limit = 1,299,999.
  4. Runs replay (reused nullifier) on every payment plus altered-proof and
     wrong-destination negative tests on the peak SPL withdrawal and SOL withdrawal,
     verifying on-chain rejection and byte-exact preservation of protected accounts.
  5. Maintains a crash-safe rent ledger (rent_ledger.json) recording every account,
     program, buffer, rent lamports, and close signature for recover.py.

Safety: refuses mainnet genesis unconditionally; refuses devnet genesis unless
--allow-devnet is explicitly passed.
"""
from __future__ import annotations

import argparse
import base64
import concurrent.futures
import hashlib
import json
import os
import secrets
import shutil
import subprocess
import sys
import time
import urllib.request
from pathlib import Path
from typing import Any

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
SYSTEM_PROGRAM = "11111111111111111111111111111111"
TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
NOOP_PROGRAM = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
LOADER_V3_BUFFER_HEADER = 37
LOADER_V3_PROGRAMDATA_HEADER = 45
SETTLE_CU_LIMIT = 1_299_999
DOMAIN_HEX = "55" * 32


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


class RpcClient:
    def __init__(self, url: str) -> None:
        self.url = url

    def call(self, method: str, params: list[Any] | None = None, timeout: int = 60) -> Any:
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
        req = urllib.request.Request(self.url, data=body, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            payload = json.load(resp)
        if "error" in payload and payload["error"] is not None:
            raise RuntimeError(f"RPC {method} error: {payload['error']}")
        return payload["result"]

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
        return base64.b64decode(info["data"][0])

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

    def confirm_and_fetch(self, sig: str, timeout: float = 90.0) -> dict[str, Any]:
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            st = self.call("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
            if st is not None and st.get("confirmationStatus") in ("confirmed", "finalized"):
                tx = self.call(
                    "getTransaction",
                    [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}],
                )
                if tx is not None:
                    return tx
            time.sleep(0.15)
        raise TimeoutError(f"timeout waiting for confirmation of {sig}")


class RentLedger:
    def __init__(self, path: Path, meta: dict[str, Any]) -> None:
        self.path = path
        self.data: dict[str, Any] = {
            "meta": meta,
            "programs": [],
            "buffers": [],
            "accounts": [],
            "transactions": [],
            "recovery": None,
        }
        self.save()

    def save(self) -> None:
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.data, indent=2) + "\n")
        os.replace(tmp, self.path)

    def add_program(self, rec: dict[str, Any]) -> None:
        self.data["programs"].append(rec)
        self.save()

    def add_buffer(self, rec: dict[str, Any]) -> None:
        self.data["buffers"].append(rec)
        self.save()

    def update_buffer(self, address: str, **fields: Any) -> None:
        for b in self.data["buffers"]:
            if b["address"] == address:
                b.update(fields)
                break
        self.save()

    def add_account(self, rec: dict[str, Any]) -> None:
        for existing in self.data["accounts"]:
            if existing["address"] == rec["address"]:
                existing.update(rec)
                self.save()
                return
        self.data["accounts"].append(rec)
        self.save()

    def mark_account_closed(self, address: str, recovered: int, close_sig: str) -> None:
        for a in self.data["accounts"]:
            if a["address"] == address:
                a["status"] = "closed"
                a["lamports_recovered"] = recovered
                a["close_signature"] = close_sig
                break
        self.save()

    def add_tx(self, rec: dict[str, Any]) -> None:
        self.data["transactions"].append(rec)
        self.save()


def run_cmd(cmd: list[str], env: dict[str, str] | None = None, check: bool = True) -> subprocess.CompletedProcess[str]:
    merged = os.environ.copy()
    if env:
        merged.update(env)
    proc = subprocess.run(cmd, text=True, capture_output=True, env=merged)
    if check and proc.returncode != 0:
        raise RuntimeError(f"command failed ({proc.returncode}): {' '.join(cmd)}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}")
    return proc


def call_helper(helper_bin: Path, payload: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run(
        [str(helper_bin)],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"v2_rpc_helper failed ({proc.returncode}):\nstderr:\n{proc.stderr}\nstdout:\n{proc.stdout}")
    return json.loads(proc.stdout)


def gen_keypair(solana_keygen: str, path: Path) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        run_cmd([solana_keygen, "new", "--no-bip39-passphrase", "--silent", "--force", "-o", str(path)])
        os.chmod(path, 0o600)
    return run_cmd([solana_keygen, "pubkey", str(path)]).stdout.strip()


def pubkey_of(solana_keygen: str, path: Path) -> str:
    return run_cmd([solana_keygen, "pubkey", str(path)]).stdout.strip()


def send_tx_v1(
    rpc: RpcClient,
    helper_bin: Path,
    ledger: RentLedger,
    label: str,
    keypair_paths: list[Path],
    instructions: list[dict[str, Any]],
    cu_limit: int = 400_000,
    priority_fee: int = 0,
    skip_preflight: bool = False,
    expect_failure: bool = False,
    blockhash: str | None = None,
) -> dict[str, Any]:
    bh = blockhash or rpc.get_latest_blockhash()
    signed = call_helper(
        helper_bin,
        {
            "action": "sign_tx_v1",
            "keypair_paths": [str(p) for p in keypair_paths],
            "instructions": instructions,
            "blockhash": bh,
            "cu_limit": cu_limit,
            "priority_fee": priority_fee,
            "heap_bytes": 256 * 1024,
            "loaded_data_limit": 8 * 1024 * 1024,
        },
    )
    wire = bytes.fromhex(signed["wire_hex"])
    tx_bytes = int(signed["bytes"])
    sig = rpc.send_raw_tx(wire, skip_preflight=skip_preflight)
    tx = rpc.confirm_and_fetch(sig)
    meta = tx["meta"]
    err = meta.get("err")
    cu = int(meta.get("computeUnitsConsumed", 0))
    fee = int(meta.get("fee", 0))
    if not expect_failure and err is not None:
        logs = "\n".join(meta.get("logMessages") or [])
        raise RuntimeError(f"tx {label} ({sig}) failed unexpectedly: err={err}\nlogs:\n{logs}")
    if expect_failure and err is None:
        raise RuntimeError(f"tx {label} ({sig}) unexpectedly succeeded (expected failure)!")
    ret_b64 = (meta.get("returnData") or {}).get("data", [None])[0]
    ret_bytes = base64.b64decode(ret_b64) if ret_b64 else b""
    rec = {
        "label": label,
        "signature": sig,
        "slot": tx.get("slot"),
        "cu_limit": cu_limit,
        "cu_consumed": cu,
        "tx_bytes": tx_bytes,
        "fee_lamports": fee,
        "err": err,
        "return_data_bytes": len(ret_bytes),
        "return_data_sha256": hashlib.sha256(ret_bytes).hexdigest() if ret_bytes else None,
        "log_tail": (meta.get("logMessages") or [])[-6:],
    }
    ledger.add_tx(rec)
    return rec


def deploy_upgradeable(
    solana_bin: str,
    solana_keygen: str,
    rpc: RpcClient,
    ledger: RentLedger,
    name: str,
    so_path: Path,
    prog_kp: Path,
    buf_kp: Path,
    auth_kp: Path,
    rpc_url: str,
) -> dict[str, Any]:
    prog_id = gen_keypair(solana_keygen, prog_kp)
    buf_id = gen_keypair(solana_keygen, buf_kp)
    elf_bytes = so_path.stat().st_size
    elf_sha = sha256_file(so_path)
    buf_rent = rpc.get_rent_min(LOADER_V3_BUFFER_HEADER + elf_bytes)
    pd_rent = rpc.get_rent_min(LOADER_V3_PROGRAMDATA_HEADER + elf_bytes)
    prog_rent = rpc.get_rent_min(36)

    # Record buffer & program BEFORE sending any tx so crash-recovery always finds them.
    ledger.add_buffer(
        {
            "name": f"{name}_buffer",
            "address": buf_id,
            "keypair_path": str(buf_kp),
            "space_bytes": LOADER_V3_BUFFER_HEADER + elf_bytes,
            "rent_lamports": buf_rent,
            "status": "allocating",
        }
    )

    bal_before = rpc.get_balance(pubkey_of(solana_keygen, auth_kp))
    t0 = time.monotonic()
    # Write buffer first (resumable, explicit buffer keypair), then deploy from buffer.
    wb = run_cmd(
        [
            solana_bin,
            "-u",
            rpc_url,
            "program",
            "write-buffer",
            str(so_path),
            "--buffer",
            str(buf_kp),
            "--buffer-authority",
            str(auth_kp),
            "--keypair",
            str(auth_kp),
            "--use-rpc",
        ]
    )
    ledger.update_buffer(buf_id, status="written")
    dep = run_cmd(
        [
            solana_bin,
            "-u",
            rpc_url,
            "program",
            "deploy",
            "--buffer",
            str(buf_kp),
            "--program-id",
            str(prog_kp),
            "--upgrade-authority",
            str(auth_kp),
            "--keypair",
            str(auth_kp),
            "--max-len",
            str(elf_bytes),
            "--use-rpc",
            "--output",
            "json",
        ]
    )
    elapsed = round(time.monotonic() - t0, 2)
    dep_json = json.loads(dep.stdout)
    dep_sig = dep_json.get("signature", "")
    # Deploy consumes & closes the buffer into ProgramData.
    ledger.update_buffer(buf_id, status="consumed_by_deploy")

    show = json.loads(
        run_cmd([solana_bin, "-u", rpc_url, "program", "show", prog_id, "--output", "json"]).stdout
    )
    auth_pk = pubkey_of(solana_keygen, auth_kp)
    if show.get("authority") != auth_pk:
        raise RuntimeError(f"program {name} ({prog_id}) authority mismatch: got {show.get('authority')}, expected {auth_pk}")

    pd_addr = show["programdataAddress"]
    pd_info = rpc.get_account_info(pd_addr)
    prog_info = rpc.get_account_info(prog_id)
    pd_lamports = int(pd_info["lamports"]) if pd_info else pd_rent
    prog_lamports = int(prog_info["lamports"]) if prog_info else prog_rent
    bal_after = rpc.get_balance(auth_pk)

    rec = {
        "name": name,
        "program_id": prog_id,
        "programdata_address": pd_addr,
        "upgrade_authority": auth_pk,
        "upgradeable": True,
        "elf_bytes": elf_bytes,
        "elf_sha256": elf_sha,
        "program_rent_lamports": prog_lamports,
        "programdata_rent_lamports": pd_lamports,
        "buffer_peak_rent_lamports": buf_rent,
        "deploy_signature": dep_sig,
        "deploy_seconds": elapsed,
        "authority_delta_lamports": bal_before - bal_after,
        "status": "deployed",
        "lamports_recovered": 0,
        "close_signature": None,
    }
    ledger.add_program(rec)
    log(
        f"Deployed UPGRADEABLE {name}: id={prog_id} pd={pd_addr} elf={elf_bytes}B "
        f"pd_rent={pd_lamports} buf_peak={buf_rent} sig={dep_sig} ({elapsed}s)"
    )
    return rec


def build_verifier_for_ids(
    workspace: Path,
    agave_bin: Path,
    out_dir: Path,
    pool_id: str,
    registry_id: str,
) -> Path:
    sbf_out = out_dir / "verifier_sbf"
    sbf_out.mkdir(parents=True, exist_ok=True)
    log(f"Building F5H-A2T sBPFv3 verifier bound to pool={pool_id} registry={registry_id} ...")
    env = {
        "PATH": f"{agave_bin}:{Path.home() / '.cargo/bin'}:{os.environ.get('PATH', '')}",
        "ASPIS_R1_POOL_PROGRAM_ID": pool_id,
        "ASPIS_R1_REGISTRY_PROGRAM_ID": registry_id,
        "CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS": "-C link-arg=--threads=1",
    }
    cmd = [
        "systemd-run",
        "--user",
        "--scope",
        "-p",
        "MemoryHigh=6G",
        "-p",
        "MemoryMax=8G",
        "-p",
        "MemorySwapMax=0",
        "cargo-build-sbf",
        "--tools-version",
        "v1.57",
        "--arch",
        "v3",
        "--manifest-path",
        str(workspace / "programs/r1-cost-probe/Cargo.toml"),
        "--sbf-out-dir",
        str(sbf_out),
        "--features",
        "aspis",
        "--",
        "-j",
        "1",
        "--locked",
    ]
    proc = run_cmd(cmd, env=env)
    (out_dir / "build_verifier.log").write_text(proc.stdout + "\n" + proc.stderr)
    frames = (proc.stdout + proc.stderr).count("overflows the maximum allowed frame space")
    so_path = sbf_out / "aspis_r1_cost_probe_program.so"
    if not so_path.exists():
        raise RuntimeError(f"verifier build did not produce {so_path}")
    log(f"Built verifier ELF: {so_path.stat().st_size} B, sha256={sha256_file(so_path)}, frame_diagnostics={frames}")
    return so_path


def snapshot_accounts(rpc: RpcClient, keys: list[str]) -> list[tuple[str, int | None, bytes | None]]:
    out = []
    for k in keys:
        info = rpc.get_account_info(k)
        if info is None:
            out.append((k, None, None))
        else:
            out.append((k, int(info["lamports"]), base64.b64decode(info["data"][0])))
    return out


def parallel_upload(
    rpc: RpcClient,
    helper_bin: Path,
    payer_kp: Path,
    write_ixs: list[dict[str, Any]],
    workers: int = 8,
) -> tuple[list[str], float, list[int]]:
    bh = rpc.get_latest_blockhash()
    signed_txs: list[tuple[bytes, int]] = []
    for ix in write_ixs:
        s = call_helper(
            helper_bin,
            {
                "action": "sign_tx_v1",
                "keypair_paths": [str(payer_kp)],
                "instructions": [ix],
                "blockhash": bh,
                "cu_limit": 50_000,
                "priority_fee": 0,
            },
        )
        signed_txs.append((bytes.fromhex(s["wire_hex"]), int(s["bytes"])))

    t0 = time.monotonic()

    def _send_one(wire: bytes) -> str:
        sig = rpc.send_raw_tx(wire, skip_preflight=False)
        tx = rpc.confirm_and_fetch(sig)
        if tx["meta"].get("err") is not None:
            raise RuntimeError(f"upload chunk {sig} failed: {tx['meta']['err']}")
        return sig

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        sigs = list(ex.map(_send_one, [w for w, _ in signed_txs]))
    elapsed = time.monotonic() - t0
    return sigs, elapsed, [sz for _, sz in signed_txs]


def wait_for_slot(rpc: RpcClient, target_slot: int, timeout: float = 60.0) -> int:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        cur = rpc.get_slot("confirmed")
        if cur >= target_slot:
            return cur
        time.sleep(0.25)
    raise TimeoutError(f"timeout waiting for slot {target_slot}")


def main() -> None:
    ap = argparse.ArgumentParser(description="Real-RPC client for Aspis V2 F5H-A2T")
    ap.add_argument("--rpc-url", default="http://127.0.0.1:18899")
    ap.add_argument("--allow-devnet", action="store_true", help="Required if target cluster is devnet")
    ap.add_argument("--authority-keypair", required=True, type=Path, help="Upgrade authority & deploy payer keypair path")
    ap.add_argument("--payer-keypair", type=Path, default=None, help="Transaction payer keypair path (defaults to authority)")
    ap.add_argument("--helper-bin", required=True, type=Path, help="Path to compiled v2_rpc_helper binary")
    ap.add_argument("--pool-so", required=True, type=Path, help="Path to w24 aspis_pool.so")
    ap.add_argument("--verifier-so", type=Path, default=None, help="Prebuilt verifier .so (optional; else built bound to fresh IDs)")
    ap.add_argument("--workspace", type=Path, default=None, help="Rust workspace path for --build-verifier")
    ap.add_argument("--registry-program", default=None, help="Existing registry program pubkey (else deploy --registry-so)")
    ap.add_argument("--registry-so", type=Path, default=None, help="Path to aspis_registry.so to deploy fresh upgradeable")
    ap.add_argument("--upload-program", default=None, help="Existing upload program pubkey (else deploy --upload-so)")
    ap.add_argument("--upload-so", type=Path, default=None, help="Path to aspis_upload.so to deploy fresh upgradeable")
    ap.add_argument("--agave-bin", type=Path, required=True, help="Directory with solana, solana-keygen, spl-token, cargo-build-sbf")
    ap.add_argument("--out-dir", required=True, type=Path, help="Output directory for keys, ledger, and evidence")
    ap.add_argument("--proof-cache-dir", type=Path, default=None, help="Directory for caching generated F5H-A2T proofs")
    ap.add_argument("--upload-workers", type=int, default=8, help="Parallel workers for proof chunk upload")
    args = ap.parse_args()

    solana_bin = str(args.agave_bin / "solana")
    keygen_bin = str(args.agave_bin / "solana-keygen")
    spl_bin = str(args.agave_bin / "spl-token")

    args.out_dir.mkdir(parents=True, exist_ok=True)
    keys_dir = args.out_dir / "keys"
    keys_dir.mkdir(parents=True, exist_ok=True)
    proof_cache = args.proof_cache_dir or (args.out_dir / "proof-cache")
    proof_cache.mkdir(parents=True, exist_ok=True)

    auth_kp = args.authority_keypair.resolve()
    payer_kp = (args.payer_keypair or auth_kp).resolve()
    auth_pk = pubkey_of(keygen_bin, auth_kp)
    payer_pk = pubkey_of(keygen_bin, payer_kp)

    rpc = RpcClient(args.rpc_url)
    genesis = rpc.get_genesis_hash()
    version = rpc.get_version()
    if genesis == MAINNET_GENESIS:
        raise SystemExit("REFUSING to run against mainnet genesis!")
    if genesis == DEVNET_GENESIS and not args.allow_devnet:
        raise SystemExit("REFUSING to run against devnet without --allow-devnet!")

    # Check SPL Noop carrier program is loaded
    noop_info = rpc.get_account_info(NOOP_PROGRAM)
    if noop_info is None or not noop_info.get("executable"):
        raise SystemExit(f"SPL Noop program {NOOP_PROGRAM} is not deployed/executable on cluster!")

    rent_0 = rpc.get_rent_min(0)
    rent_1000 = rpc.get_rent_min(1000)
    lamports_per_byte = (rent_1000 - rent_0) // 1000
    auth_bal_start = rpc.get_balance(auth_pk)
    payer_bal_start = rpc.get_balance(payer_pk)
    log(
        f"Connected: version={version} genesis={genesis} rent_0={rent_0} "
        f"lamports_per_byte={lamports_per_byte} auth_bal={auth_bal_start} payer_bal={payer_bal_start}"
    )

    ledger = RentLedger(
        args.out_dir / "rent_ledger.json",
        {
            "cluster_version": version,
            "genesis_hash": genesis,
            "rent_0_lamports": rent_0,
            "lamports_per_byte": lamports_per_byte,
            "authority": auth_pk,
            "payer": payer_pk,
            "authority_balance_start": auth_bal_start,
            "payer_balance_start": payer_bal_start,
            "started_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        },
    )

    # 1. Deploy aux Registry / Upload if requested; else reuse provided program IDs
    if args.registry_program:
        registry_id = args.registry_program
        log(f"Reusing existing registry program: {registry_id}")
    else:
        if args.registry_so is None:
            raise SystemExit("Specify either --registry-program or --registry-so")
        reg_rec = deploy_upgradeable(
            solana_bin, keygen_bin, rpc, ledger, "aspis_registry", args.registry_so,
            keys_dir / "registry-program.json", keys_dir / "registry-buffer.json", auth_kp, args.rpc_url,
        )
        registry_id = reg_rec["program_id"]

    if args.upload_program:
        upload_id = args.upload_program
        log(f"Reusing existing upload program: {upload_id}")
    else:
        if args.upload_so is None:
            raise SystemExit("Specify either --upload-program or --upload-so")
        up_rec = deploy_upgradeable(
            solana_bin, keygen_bin, rpc, ledger, "aspis_upload", args.upload_so,
            keys_dir / "upload-program.json", keys_dir / "upload-buffer.json", auth_kp, args.rpc_url,
        )
        upload_id = up_rec["program_id"]

    # 2. Deploy fresh UPGRADEABLE Pool program
    pool_rec = deploy_upgradeable(
        solana_bin, keygen_bin, rpc, ledger, "aspis_pool_w24", args.pool_so,
        keys_dir / "pool-program.json", keys_dir / "pool-buffer.json", auth_kp, args.rpc_url,
    )
    pool_id = pool_rec["program_id"]

    # 3. Build (if needed) and deploy fresh UPGRADEABLE Verifier program (F5H-A2T)
    if args.verifier_so is not None:
        verifier_so = args.verifier_so
    else:
        if args.workspace is None:
            raise SystemExit("Specify --workspace to build verifier bound to fresh Pool/Registry IDs, or --verifier-so")
        verifier_so = build_verifier_for_ids(args.workspace, args.agave_bin, args.out_dir, pool_id, registry_id)

    ver_rec = deploy_upgradeable(
        solana_bin, keygen_bin, rpc, ledger, "aspis_verifier_f5h_a2t", verifier_so,
        keys_dir / "verifier-program.json", keys_dir / "verifier-buffer.json", auth_kp, args.rpc_url,
    )
    verifier_id = ver_rec["program_id"]

    # 4. Create throwaway test identities & SPL mint/token accounts
    depositor_kp = keys_dir / "test-depositor.json"
    sol_dest_kp = keys_dir / "test-sol-dest.json"
    sol_wrong_dest_kp = keys_dir / "test-sol-wrong-dest.json"
    sol_payout_kp = keys_dir / "test-sol-payout.json"
    reg_auth_kp = keys_dir / "test-reg-authority.json"
    mint_kp = keys_dir / "test-spl-mint.json"
    src_ata_kp = keys_dir / "test-spl-src.json"
    dest_ata_kp = keys_dir / "test-spl-dest.json"
    wrong_dest_ata_kp = keys_dir / "test-spl-wrong-dest.json"
    payout_ata_kp = keys_dir / "test-spl-payout.json"

    depositor_pk = gen_keypair(keygen_bin, depositor_kp)
    sol_dest_pk = gen_keypair(keygen_bin, sol_dest_kp)
    sol_wrong_dest_pk = gen_keypair(keygen_bin, sol_wrong_dest_kp)
    sol_payout_pk = gen_keypair(keygen_bin, sol_payout_kp)
    reg_auth_pk = gen_keypair(keygen_bin, reg_auth_kp)
    mint_pk = gen_keypair(keygen_bin, mint_kp)
    src_tok_pk = gen_keypair(keygen_bin, src_ata_kp)
    dest_tok_pk = gen_keypair(keygen_bin, dest_ata_kp)
    wrong_dest_tok_pk = gen_keypair(keygen_bin, wrong_dest_ata_kp)
    payout_tok_pk = gen_keypair(keygen_bin, payout_ata_kp)

    # Fund throwaway SOL dest/wrong_dest/payout with rent-exempt minimum so SOL transfers land cleanly
    for name, kp, pk in [
        ("test_sol_dest", sol_dest_kp, sol_dest_pk),
        ("test_sol_wrong_dest", sol_wrong_dest_kp, sol_wrong_dest_pk),
        ("test_sol_payout", sol_payout_kp, sol_payout_pk),
    ]:
        out = run_cmd([solana_bin, "-u", args.rpc_url, "transfer", pk, str(rent_0 / 1e9), "--keypair", str(payer_kp), "--allow-unfunded-recipient"])
        ledger.add_account({
            "name": name, "kind": "test_sol_account", "address": pk, "keypair_path": str(kp),
            "space_bytes": 0, "rent_lamports": rent_0, "recoverable": True, "status": "open",
        })

    # Create SPL mint (decimals=6, authority=depositor, fee-payer=payer) and 4 token accounts owned by depositor
    run_cmd([
        spl_bin, "-u", args.rpc_url, "create-token", "--decimals", "6",
        "--mint-authority", depositor_pk, "--fee-payer", str(payer_kp), str(mint_kp),
    ])
    mint_rent = rpc.get_rent_min(82)
    ledger.add_account({
        "name": "test_spl_mint", "kind": "spl_mint", "address": mint_pk,
        "space_bytes": 82, "rent_lamports": mint_rent, "recoverable": False, "status": "open",
    })
    tok_rent = rpc.get_rent_min(165)
    for name, akp, apk in [
        ("test_spl_src", src_ata_kp, src_tok_pk),
        ("test_spl_dest", dest_ata_kp, dest_tok_pk),
        ("test_spl_wrong_dest", wrong_dest_ata_kp, wrong_dest_tok_pk),
        ("test_spl_payout", payout_ata_kp, payout_tok_pk),
    ]:
        run_cmd([
            spl_bin, "-u", args.rpc_url, "create-account", mint_pk, str(akp),
            "--owner", depositor_pk, "--fee-payer", str(payer_kp),
        ])
        ledger.add_account({
            "name": name, "kind": "spl_token_account", "address": apk, "owner_keypair_path": str(depositor_kp),
            "mint": mint_pk, "space_bytes": 165, "rent_lamports": tok_rent, "recoverable": True, "status": "open",
        })
    # Mint 10,000,000 base units (= 10,000 pool units at decimals=6 -> unit=1,000) to src_tok_pk
    run_cmd([
        spl_bin, "-u", args.rpc_url, "mint", mint_pk, "10", src_tok_pk,
        "--mint-authority", str(depositor_kp), "--fee-payer", str(payer_kp),
    ])
    log(f"Created SPL test mint {mint_pk} and funded source token account {src_tok_pk}")

    # 5. Derive all w24 Pool & Registry PDAs
    addrs = call_helper(
        args.helper_bin,
        {
            "action": "derive_addresses",
            "pool_program": pool_id,
            "verifier_program": verifier_id,
            "registry_program": registry_id,
            "spl_mint": mint_pk,
        },
    )

    # 6. Initialise native SOL and SPL pools (AS2I) + V1 registries
    master_rent = rpc.get_rent_min(384)
    lane_rent = rpc.get_rent_min(848)
    page_rent = rpc.get_rent_min(5184)
    ckpt_rent = rpc.get_rent_min(200)
    marker_rent = rpc.get_rent_min(208)
    reg_v1_rent = rpc.get_rent_min(104)
    ent_v1_rent = rpc.get_rent_min(192)
    proof_rent = rpc.get_rent_min(848 + 57842)
    vcheck_rent = rpc.get_rent_min(1768)

    for label, native, asset_id, info_key in [
        ("sol", True, 1, "sol"),
        ("spl", False, 77, "spl"),
    ]:
        pinfo = addrs[info_key]
        init_res = call_helper(
            args.helper_bin,
            {
                "action": "build_init_w24",
                "pool_program": pool_id,
                "registry_program": registry_id,
                "payer": payer_pk,
                "native": native,
                "spl_mint": mint_pk,
                "domain_hex": DOMAIN_HEX,
                "asset_id": asset_id,
            },
        )
        tx_rec = send_tx_v1(
            rpc, args.helper_bin, ledger, f"init_{label}_pool", [payer_kp], [init_res["instruction"]], cu_limit=300_000,
        )
        log(f"Initialised {label.upper()} w24 pool: master={pinfo['master']} sig={tx_rec['signature']} CU={tx_rec['cu_consumed']}")
        ledger.add_account({"name": f"{label}_master", "kind": "pool_pda", "address": pinfo["master"], "space_bytes": 384, "rent_lamports": master_rent, "recoverable": False, "status": "open"})
        for idx, l in enumerate(pinfo["lanes"]):
            ledger.add_account({"name": f"{label}_lane_{idx}", "kind": "pool_pda", "address": l["address"], "space_bytes": 848, "rent_lamports": lane_rent, "recoverable": False, "status": "open"})
        v_space = 0 if native else 165
        v_rent = rent_0 if native else tok_rent
        ledger.add_account({"name": f"{label}_vault", "kind": "pool_vault", "address": pinfo["vault"], "space_bytes": v_space, "rent_lamports": v_rent, "recoverable": False, "status": "open"})

        # Register upgradeable verifier in V1 registry (Initialize -> Schedule -> wait -> Activate -> Freeze)
        reg_init_res = call_helper(
            args.helper_bin,
            {
                "action": "build_registry_v1",
                "registry_program": registry_id,
                "verifier_program": verifier_id,
                "master": pinfo["master"],
                "authority": reg_auth_pk,
                "payer": payer_pk,
                "activation_slot": 1,
                "min_delay_slots": 1,
            },
        )
        r1 = send_tx_v1(rpc, args.helper_bin, ledger, f"registry_v1_init_{label}", [payer_kp, reg_auth_kp], [reg_init_res["init_ix"]], cu_limit=200_000)
        cur_slot = rpc.get_slot("processed")
        act_slot = cur_slot + 12
        reg_ixs = call_helper(
            args.helper_bin,
            {
                "action": "build_registry_v1",
                "registry_program": registry_id,
                "verifier_program": verifier_id,
                "master": pinfo["master"],
                "authority": reg_auth_pk,
                "payer": payer_pk,
                "activation_slot": act_slot,
                "min_delay_slots": 1,
            },
        )
        r2 = send_tx_v1(rpc, args.helper_bin, ledger, f"registry_v1_schedule_{label}", [payer_kp, reg_auth_kp], [reg_ixs["schedule_ix"]], cu_limit=200_000)
        wait_for_slot(rpc, act_slot + 1)
        r3 = send_tx_v1(rpc, args.helper_bin, ledger, f"registry_v1_activate_{label}", [payer_kp, reg_auth_kp], [reg_ixs["activate_ix"]], cu_limit=200_000)
        r4 = send_tx_v1(rpc, args.helper_bin, ledger, f"registry_v1_freeze_{label}", [payer_kp, reg_auth_kp], [reg_ixs["freeze_ix"]], cu_limit=200_000)
        log(f"Registered & froze V1 registry for {label.upper()} master (init={r1['signature'][:12]}.. freeze={r4['signature'][:12]}..)")
        reg_actual = rpc.get_account_info(reg_ixs["registry_pda"])
        ent_actual = rpc.get_account_info(reg_ixs["entry_pda"])
        ledger.add_account({"name": f"{label}_registry_v1", "kind": "registry_pda", "address": reg_ixs["registry_pda"], "space_bytes": len(base64.b64decode(reg_actual["data"][0])), "rent_lamports": int(reg_actual["lamports"]), "recoverable": False, "status": "open"})
        ledger.add_account({"name": f"{label}_entry_v1", "kind": "registry_pda", "address": reg_ixs["entry_pda"], "space_bytes": len(base64.b64decode(ent_actual["data"][0])), "rent_lamports": int(ent_actual["lamports"]), "recoverable": False, "status": "open"})

    # 7. Provision all 8 lanes of BOTH SOL and SPL pools with real deposits (AS2D)
    #    We pick deterministic seeds so every lane 0..7 gets at least 1 deposit (initializing
    #    all 8 root-history page-0 accounts so every nullifier output_lane runs in SamePage mode,
    #    matching arity.csv!). The first 4 notes (amount=50 units) are spent in the 4 payments per asset;
    #    the remaining lanes get minimal 1-unit provisioning deposits (0.001 SOL each).
    pool_notes: dict[str, list[dict[str, Any]]] = {"sol": [], "spl": []}
    pool_lane_commits: dict[str, list[list[str]]] = {"sol": [[] for _ in range(8)], "spl": [[] for _ in range(8)]}
    pool_checkpoints: dict[str, dict[str, Any]] = {}

    for label, native, asset_id in [("spl", False, 77), ("sol", True, 1)]:
        pinfo = addrs[label]
        lane_counts = [0] * 8
        # First deposit 4 spendable notes (amount = 50 units; withdrawal/transfer amount = 10, fee = 0 or 37 -> change >= 3)
        seed_cursor = 0x1000 if native else 0x2000
        for k in range(4):
            dep_res = call_helper(
                args.helper_bin,
                {
                    "action": "build_deposit_w24",
                    "pool_program": pool_id,
                    "payer": payer_pk,
                    "native": native,
                    "spl_mint": mint_pk,
                    "source_token_account": src_tok_pk,
                    "depositor_authority": depositor_pk,
                    "asset_id": asset_id,
                    "note_seed": seed_cursor,
                    "amount": 50,
                    "lane_leaf_counts": lane_counts,
                },
            )
            seed_cursor += 1
            signers = [payer_kp] if native else [payer_kp, depositor_kp]
            tx_rec = send_tx_v1(rpc, args.helper_bin, ledger, f"deposit_{label}_spend_{k}", signers, [dep_res["instruction"]], cu_limit=900_000)
            lid = int(dep_res["lane_id"])
            if dep_res["is_genesis"]:
                ledger.add_account({"name": f"{label}_lane{lid}_page0", "kind": "pool_pda", "address": dep_res["page0_address"], "space_bytes": 5184, "rent_lamports": page_rent, "recoverable": False, "status": "open"})
            lane_counts[lid] += 1
            pool_lane_commits[label][lid].append(dep_res["note"]["commitment_hex"])
            pool_notes[label].append(dep_res["note"])
            log(f"Deposit {label.upper()} spend-{k}: lane={lid} idx={dep_res['leaf_index']} amount=50 CU={tx_rec['cu_consumed']} sig={tx_rec['signature'][:16]}..")

        # Provision any remaining empty lanes (1 unit = 0.001 SOL / 1,000 SPL base units) so all 8 pages exist
        while any(c == 0 for c in lane_counts):
            cand = call_helper(
                args.helper_bin,
                {
                    "action": "build_deposit_w24",
                    "pool_program": pool_id,
                    "payer": payer_pk,
                    "native": native,
                    "spl_mint": mint_pk,
                    "source_token_account": src_tok_pk,
                    "depositor_authority": depositor_pk,
                    "asset_id": asset_id,
                    "note_seed": seed_cursor,
                    "amount": 1,
                    "lane_leaf_counts": lane_counts,
                },
            )
            seed_cursor += 1
            lid = int(cand["lane_id"])
            if lane_counts[lid] > 0:
                continue
            signers = [payer_kp] if native else [payer_kp, depositor_kp]
            tx_rec = send_tx_v1(rpc, args.helper_bin, ledger, f"provision_{label}_lane{lid}", signers, [cand["instruction"]], cu_limit=900_000)
            ledger.add_account({"name": f"{label}_lane{lid}_page0", "kind": "pool_pda", "address": cand["page0_address"], "space_bytes": 5184, "rent_lamports": page_rent, "recoverable": False, "status": "open"})
            lane_counts[lid] += 1
            pool_lane_commits[label][lid].append(cand["note"]["commitment_hex"])
            log(f"Provision {label.upper()} lane={lid}: amount=1 CU={tx_rec['cu_consumed']} sig={tx_rec['signature'][:16]}..")

        # Publish width-24 checkpoint 0 (AS2C)
        ckpt_res = call_helper(
            args.helper_bin,
            {
                "action": "build_checkpoint_w24",
                "pool_program": pool_id,
                "master": pinfo["master"],
                "next_checkpoint_sequence": 0,
                "payer": payer_pk,
            },
        )
        ck_rec = send_tx_v1(rpc, args.helper_bin, ledger, f"checkpoint_{label}_0", [payer_kp], [ckpt_res["instruction"]], cu_limit=500_000)
        ledger.add_account({"name": f"{label}_checkpoint_0", "kind": "pool_pda", "address": ckpt_res["checkpoint"], "space_bytes": 200, "rent_lamports": ckpt_rent, "recoverable": False, "status": "open"})
        ckpt_raw = rpc.get_account_bytes(ckpt_res["checkpoint"])
        assert ckpt_raw is not None
        pool_checkpoints[label] = {
            "address": ckpt_res["checkpoint"],
            "sequence": 0,
            "data_hex": ckpt_raw.hex(),
            "signature": ck_rec["signature"],
            "cu": ck_rec["cu_consumed"],
        }
        log(f"Published {label.upper()} checkpoint 0: {ckpt_res['checkpoint']} CU={ck_rec['cu_consumed']} sig={ck_rec['signature'][:16]}..")

    # 8. Execute all 8 payments (SOL/SPL x transfer/withdrawal x fee 0/37) + negative tests + replay!
    cases = [
        ("SPL-transfer-fee0",   "spl", False, False, 0,  0, 0x3000),
        ("SPL-transfer-fee37",  "spl", False, False, 37, 1, 0x3001),
        ("SPL-withdrawal-fee0", "spl", False, True,  0,  2, 0x3002),
        ("SPL-withdrawal-fee37","spl", False, True,  37, 3, 0x3003),
        ("SOL-transfer-fee0",   "sol", True,  False, 0,  0, 0x3010),
        ("SOL-transfer-fee37",  "sol", True,  False, 37, 1, 0x3011),
        ("SOL-withdrawal-fee0", "sol", True,  True,  0,  2, 0x3012),
        ("SOL-withdrawal-fee37","sol", True,  True,  37, 3, 0x3013),
    ]

    matrix_results: list[dict[str, Any]] = []
    negative_results: list[dict[str, Any]] = []

    for case_name, label, native, withdrawal, fee, note_idx, out_seed in cases:
        pinfo = addrs[label]
        asset_id = 1 if native else 77
        unit = 1_000_000 if native else 1_000
        dest_pk = sol_dest_pk if native else dest_tok_pk
        wdest_pk = sol_wrong_dest_pk if native else wrong_dest_tok_pk
        payout_pk = sol_payout_pk if native else payout_tok_pk
        pay_amount = 10

        # Read live on-chain lanes right before proving
        live_lanes_hex = []
        for l in pinfo["lanes"]:
            b = rpc.get_account_bytes(l["address"])
            assert b is not None
            live_lanes_hex.append(b.hex())

        stage_tag = secrets.token_hex(15)
        plan = call_helper(
            args.helper_bin,
            {
                "action": "prove_payment",
                "pool_program": pool_id,
                "verifier_program": verifier_id,
                "registry_program": registry_id,
                "upload_program": upload_id,
                "payer": payer_pk,
                "native": native,
                "withdrawal": withdrawal,
                "fee": fee,
                "amount": pay_amount,
                "asset_id": asset_id,
                "spl_mint": mint_pk,
                "domain_hex": DOMAIN_HEX,
                "destination": dest_pk,
                "wrong_destination": wdest_pk,
                "fee_payout": payout_pk,
                "output_seed": out_seed,
                "note": pool_notes[label][note_idx],
                "checkpoint_data_hex": pool_checkpoints[label]["data_hex"],
                "all_lanes_at_ckpt_commitments": pool_lane_commits[label],
                "live_lanes_hex": live_lanes_hex,
                "stage_tag": stage_tag,
                "proof_rent": proof_rent,
                "vcheck_rent": vcheck_rent,
                "proof_cache_dir": str(proof_cache),
            },
        )
        log(
            f"[{case_name}] proved {plan['proof_bytes']}B (staged {plan['staged_bytes']}B) "
            f"in {plan['prove_ms']}ms (cached={plan['prove_cached']}, attempt={plan['prove_attempt']}), "
            f"output_lane={plan['output_lane']}"
        )

        # Create proof + vcheck staging accounts
        ledger.add_account({
            "name": f"staging_proof_{case_name}", "kind": "upload_staging",
            "address": plan["proof_address"], "owner": upload_id, "seed": plan["proof_seed"],
            "space_bytes": plan["staged_bytes"], "rent_lamports": proof_rent, "recoverable": True, "status": "open",
        })
        ledger.add_account({
            "name": f"staging_vcheck_{case_name}", "kind": "verifier_checkpoint",
            "address": plan["vcheck_address"], "owner": verifier_id, "seed": plan["vcheck_seed"],
            "space_bytes": 1768, "rent_lamports": vcheck_rent, "recoverable": True, "status": "open",
        })
        create_rec = send_tx_v1(
            rpc, args.helper_bin, ledger, f"stage_create_{case_name}", [payer_kp], plan["create_staging_ixs"], cu_limit=100_000,
        )

        # Parallel upload of 16 chunks
        upload_sigs, upload_secs, upload_sizes = parallel_upload(
            rpc, args.helper_bin, payer_kp, plan["upload_write_ixs"], workers=args.upload_workers,
        )
        log(
            f"[{case_name}] staged via 1 create + {len(upload_sigs)} parallel writes "
            f"({plan['staged_bytes']}B) in {upload_secs:.2f}s"
        )

        protected = [
            pinfo["master"],
            pool_checkpoints[label]["address"],
            plan["lane_address"],
            plan["page_address"],
            plan["marker_address"],
            pinfo["vault"],
            dest_pk,
            wdest_pk,
            payout_pk,
        ]

        # Run altered-proof and wrong-destination negative tests BEFORE settling peak cases
        if case_name in ("SPL-withdrawal-fee37", "SOL-withdrawal-fee37"):
            # Negative 1: wrong destination
            snap_b = snapshot_accounts(rpc, protected)
            wd_rec = send_tx_v1(
                rpc, args.helper_bin, ledger, f"neg_wrong_dest_{case_name}", [payer_kp],
                plan["wrong_dest_ixs"], cu_limit=SETTLE_CU_LIMIT, skip_preflight=True, expect_failure=True,
            )
            snap_a = snapshot_accounts(rpc, protected)
            assert snap_b == snap_a, f"neg_wrong_dest_{case_name} mutated protected accounts!"
            negative_results.append({
                "name": f"wrong_destination_{case_name}",
                "signature": wd_rec["signature"],
                "err": wd_rec["err"],
                "cu_consumed": wd_rec["cu_consumed"],
                "state_unchanged": True,
                "log_tail": wd_rec["log_tail"],
            })
            log(f"[{case_name}] PASS negative wrong_destination rejected on-chain (sig={wd_rec['signature'][:16]}.., state_unchanged=True)")

            # Negative 2: altered proof (flip 1 byte inside staged proof account, try settle, verify unchanged, restore)
            send_tx_v1(rpc, args.helper_bin, ledger, f"neg_flip_proof_{case_name}", [payer_kp], [plan["flip_proof_ix"]], cu_limit=50_000)
            snap_b = snapshot_accounts(rpc, protected)
            ap_rec = send_tx_v1(
                rpc, args.helper_bin, ledger, f"neg_altered_proof_{case_name}", [payer_kp],
                plan["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, skip_preflight=True, expect_failure=True,
            )
            snap_a = snapshot_accounts(rpc, protected)
            assert snap_b == snap_a, f"neg_altered_proof_{case_name} mutated protected accounts!"
            negative_results.append({
                "name": f"altered_proof_{case_name}",
                "signature": ap_rec["signature"],
                "err": ap_rec["err"],
                "cu_consumed": ap_rec["cu_consumed"],
                "state_unchanged": True,
                "log_tail": ap_rec["log_tail"],
            })
            log(f"[{case_name}] PASS negative altered_proof rejected on-chain (sig={ap_rec['signature'][:16]}.., CU={ap_rec['cu_consumed']}, state_unchanged=True)")
            send_tx_v1(rpc, args.helper_bin, ledger, f"neg_restore_proof_{case_name}", [payer_kp], [plan["restore_proof_ix"]], cu_limit=50_000)

        # Record balances before settlement
        def _bal(pk: str) -> int:
            return rpc.get_balance(pk) if native else rpc.get_token_balance(pk)

        v_before = _bal(pinfo["vault"])
        d_before = _bal(dest_pk)
        p_before = _bal(payout_pk)

        # ONE-TRANSACTION SETTLEMENT (compute limit = 1,299,999)
        settle_rec = send_tx_v1(
            rpc, args.helper_bin, ledger, f"settle_{case_name}", [payer_kp],
            plan["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, skip_preflight=False, expect_failure=False,
        )
        assert settle_rec["return_data_bytes"] == plan["expected_return_data_bytes"], "return data length mismatch"
        assert settle_rec["return_data_sha256"] == plan["expected_return_data_sha256"], "return data hash mismatch"

        v_after = _bal(pinfo["vault"])
        d_after = _bal(dest_pk)
        p_after = _bal(payout_pk)
        exp_wd = (pay_amount * unit) if withdrawal else 0
        exp_fee = fee * unit
        assert v_before - v_after == exp_wd + exp_fee, f"{case_name} vault delta mismatch"
        assert d_after - d_before == exp_wd, f"{case_name} dest delta mismatch"
        assert p_after - p_before == exp_fee, f"{case_name} payout delta mismatch"

        # Record created nullifier marker PDA in rent ledger
        ledger.add_account({
            "name": f"nullifier_marker_{case_name}", "kind": "pool_pda",
            "address": plan["marker_address"], "space_bytes": 208, "rent_lamports": marker_rent,
            "recoverable": False, "status": "open",
        })

        # Negative 3: Replay / Reused nullifier (CU limit 1,299,998 for distinct signature, skip_preflight=True)
        snap_b = snapshot_accounts(rpc, protected)
        rep_rec = send_tx_v1(
            rpc, args.helper_bin, ledger, f"neg_replay_{case_name}", [payer_kp],
            plan["settle_ixs"], cu_limit=SETTLE_CU_LIMIT - 1, skip_preflight=True, expect_failure=True,
        )
        snap_a = snapshot_accounts(rpc, protected)
        assert snap_b == snap_a, f"replay {case_name} mutated protected accounts!"
        negative_results.append({
            "name": f"replay_reused_nullifier_{case_name}",
            "signature": rep_rec["signature"],
            "err": rep_rec["err"],
            "cu_consumed": rep_rec["cu_consumed"],
            "state_unchanged": True,
            "log_tail": rep_rec["log_tail"],
        })

        # Immediately close proof + vcheck staging accounts and reclaim their rent
        close_rec = send_tx_v1(
            rpc, args.helper_bin, ledger, f"stage_close_{case_name}", [payer_kp], plan["close_staging_ixs"], cu_limit=100_000,
        )
        ledger.mark_account_closed(plan["proof_address"], proof_rent, close_rec["signature"])
        ledger.mark_account_closed(plan["vcheck_address"], vcheck_rent, close_rec["signature"])

        headroom = 1_300_000 - settle_rec["cu_consumed"]
        log(
            f"PASS {case_name}: CU={settle_rec['cu_consumed']}/{SETTLE_CU_LIMIT} (headroom={headroom}) "
            f"tx_bytes={settle_rec['tx_bytes']} sig={settle_rec['signature']} "
            f"replay_rejected=True staging_closed=True"
        )
        matrix_results.append({
            "case": case_name,
            "asset": "SOL" if native else "SPL",
            "operation": "withdrawal" if withdrawal else "transfer",
            "fee": fee,
            "proof_bytes": plan["proof_bytes"],
            "staged_bytes": plan["staged_bytes"],
            "proof_sha256": plan["proof_sha256"],
            "prove_ms": plan["prove_ms"],
            "staging_create_signature": create_rec["signature"],
            "staging_write_tx_count": len(upload_sigs),
            "staging_total_tx_count": 1 + len(upload_sigs),
            "staging_upload_seconds": round(upload_secs, 3),
            "staging_max_write_tx_bytes": max(upload_sizes),
            "staging_close_signature": close_rec["signature"],
            "settle_signature": settle_rec["signature"],
            "settle_slot": settle_rec["slot"],
            "settle_cu_limit": SETTLE_CU_LIMIT,
            "settle_cu_consumed": settle_rec["cu_consumed"],
            "headroom_below_1300000": headroom,
            "settle_tx_bytes": settle_rec["tx_bytes"],
            "settle_fee_lamports": settle_rec["fee_lamports"],
            "return_data_bytes": settle_rec["return_data_bytes"],
            "return_data_sha256": settle_rec["return_data_sha256"],
            "replay_signature": rep_rec["signature"],
            "replay_err": rep_rec["err"],
            "replay_unchanged": True,
            "balances_delta": {
                "vault_delta": v_after - v_before,
                "dest_delta": d_after - d_before,
                "payout_delta": p_after - p_before,
            },
        })

    # Record pre-recovery balances in ledger
    ledger.data["meta"]["authority_balance_before_recovery"] = rpc.get_balance(auth_pk)
    ledger.data["meta"]["payer_balance_before_recovery"] = rpc.get_balance(payer_pk)
    ledger.save()

    (args.out_dir / "matrix_rpc.json").write_text(
        json.dumps(
            {
                "variant": "F5H-A2T",
                "cluster_version": version,
                "genesis_hash": genesis,
                "lamports_per_byte": lamports_per_byte,
                "pool_program": pool_id,
                "pool_elf_sha256": pool_rec["elf_sha256"],
                "verifier_program": verifier_id,
                "verifier_elf_sha256": ver_rec["elf_sha256"],
                "registry_program": registry_id,
                "upload_program": upload_id,
                "cases": matrix_results,
            },
            indent=2,
        )
        + "\n"
    )
    (args.out_dir / "negative_rpc.json").write_text(
        json.dumps({"total": len(negative_results), "all_passed": True, "tests": negative_results}, indent=2) + "\n"
    )
    peak_case = max(matrix_results, key=lambda r: r["settle_cu_consumed"])
    log(
        f"COMPLETE 8/8 payments + {len(negative_results)} negative/replay rejections! "
        f"Peak: {peak_case['case']} = {peak_case['settle_cu_consumed']} CU "
        f"(headroom {peak_case['headroom_below_1300000']})."
    )


if __name__ == "__main__":
    main()
