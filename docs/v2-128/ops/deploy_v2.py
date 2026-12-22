#!/usr/bin/env python3
"""Parameterised Aspis V2 Loader V3 deployment script.

Implements the V1 deployment authority policy for Aspis V2:
  - aspis_registry: deployed with --max-len <exact ELF bytes>, then finalised
    immutable (upgradeAuthority: null). May alternatively be reused via
    --registry-program when an immutable registry already exists on the cluster.
  - aspis_upload: deployed with --max-len <exact ELF bytes>, then finalised
    immutable (upgradeAuthority: null). May alternatively be reused via
    --upload-program when an immutable upload program already exists.
  - aspis_pool: deployed with --max-len <exact ELF bytes>, retaining the
    supplied upgrade authority (matching V1 policy).
  - aspis_r1_cost_probe_program (verifier): deployed with --max-len <exact ELF
    bytes>, then finalised immutable (upgradeAuthority: null).

Every ELF is checked for sBPFv3 e_flags == 0x3 and optional SHA-256 match
before any transaction is submitted. Each write-buffer uses an explicit
keypair stored in --buffer-dir (mode 0600) and is recorded in rent_ledger.json
before sending so a failed upload can be resumed or closed by recover.py.

After deployment, every newly deployed program is dumped back from chain and
compared byte for byte against the local ELF SHA-256, and its on-chain
upgrade authority is verified against policy.

Safety:
  - Refuses mainnet genesis unconditionally.
  - Refuses non-loopback RPC URLs unless --allow-devnet is explicitly passed.
  - Refuses devnet genesis unless --allow-devnet is passed.
  - No program ids, keypair paths, RPC URLs, or host details are hardcoded.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import struct
import subprocess
import tempfile
import time
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
LOADER_V3 = "BPFLoaderUpgradeab1e11111111111111111111111"
LOADER_V3_BUFFER_HEADER = 37
LOADER_V3_PROGRAMDATA_HEADER = 45
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def b58encode(raw: bytes) -> str:
    n = int.from_bytes(raw, "big")
    out = ""
    while n:
        n, rem = divmod(n, 58)
        out = B58[rem] + out
    return "1" * (len(raw) - len(raw.lstrip(b"\x00"))) + out


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_sbpfv3_elf(path: Path) -> int:
    data = path.read_bytes()
    if len(data) < 52 or data[:4] != b"\x7fELF":
        raise SystemExit(f"Not an ELF file: {path}")
    ei_class = data[4]
    ei_data = data[5]
    if ei_class != 2 or ei_data != 1:
        raise SystemExit(f"Expected 64-bit little-endian ELF for {path}")
    # Elf64_Ehdr.e_flags sits at offset 48 (4 bytes LE)
    e_flags = struct.unpack_from("<I", data, 48)[0]
    if e_flags != 0x3:
        raise SystemExit(f"Expected sBPFv3 e_flags=0x3 for {path}, got {hex(e_flags)}")
    return len(data)


def rpc_call(url: str, method: str, params: list[Any] | None = None) -> Any:
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        payload = json.load(resp)
    if payload.get("error") is not None:
        raise RuntimeError(f"RPC {method} error: {payload['error']}")
    return payload["result"]


def get_balance(url: str, pk: str) -> int:
    return int(rpc_call(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


def get_rent_min(url: str, space: int) -> int:
    return int(rpc_call(url, "getMinimumBalanceForRentExemption", [space]))


def get_programdata_info(url: str, program_id: str) -> tuple[str, str | None, str]:
    acct = rpc_call(url, "getAccountInfo", [program_id, {"encoding": "base64", "commitment": "confirmed"}])["value"]
    if acct is None or acct.get("owner") != LOADER_V3 or not acct.get("executable"):
        raise RuntimeError(f"Program {program_id} missing or not Loader V3 executable")
    pdata = base64.b64decode(acct["data"][0], validate=True)
    if pdata[:4] != b"\x02\x00\x00\x00" or len(pdata) != 36:
        raise RuntimeError(f"Invalid Loader V3 Program account for {program_id}")
    pd_addr = b58encode(pdata[4:36])
    pd_acct = rpc_call(url, "getAccountInfo", [pd_addr, {"encoding": "base64", "commitment": "confirmed"}])["value"]
    if pd_acct is None or pd_acct.get("owner") != LOADER_V3:
        raise RuntimeError(f"ProgramData {pd_addr} missing or wrong owner")
    pd_bytes = base64.b64decode(pd_acct["data"][0], validate=True)
    if pd_bytes[:4] != b"\x03\x00\x00\x00" or len(pd_bytes) <= LOADER_V3_PROGRAMDATA_HEADER:
        raise RuntimeError(f"Invalid ProgramData header for {pd_addr}")
    auth = b58encode(pd_bytes[13:45]) if pd_bytes[12] == 1 else None
    digest = hashlib.sha256(pd_bytes[LOADER_V3_PROGRAMDATA_HEADER:]).hexdigest()
    return pd_addr, auth, digest


def run_cmd(cmd: list[str], check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, text=True, capture_output=True)
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def save_json_atomic(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    os.replace(tmp, path)


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Deploy Aspis V2 programs with V1 authority policy")
    ap.add_argument("--rpc-url", required=True, help="Solana JSON-RPC endpoint URL")
    ap.add_argument("--allow-devnet", action="store_true", help="Required if cluster genesis matches devnet")
    ap.add_argument("--agave-bin", required=True, type=Path, help="Directory containing solana and solana-keygen")
    ap.add_argument("--authority-keypair", required=True, type=Path, help="Upgrade/buffer authority keypair JSON path")
    ap.add_argument("--payer-keypair", type=Path, default=None, help="Fee/rent payer keypair (defaults to authority)")
    ap.add_argument("--buffer-dir", required=True, type=Path, help="Directory to store owned deploy-buffer keypairs (0600)")
    ap.add_argument("--ledger", required=True, type=Path, help="Path to rent_ledger.json (created or updated)")
    ap.add_argument("--out-manifest", required=True, type=Path, help="Path to write deploy_manifest.json")

    ap.add_argument("--pool-so", required=True, type=Path)
    ap.add_argument("--pool-keypair", required=True, type=Path)
    ap.add_argument("--expected-pool-sha256", default=None)

    ap.add_argument("--verifier-so", required=True, type=Path)
    ap.add_argument("--verifier-keypair", required=True, type=Path)
    ap.add_argument("--expected-verifier-sha256", default=None)

    ap.add_argument("--registry-so", type=Path, default=None)
    ap.add_argument("--registry-keypair", type=Path, default=None)
    ap.add_argument("--registry-program", default=None, help="Reuse an existing immutable registry program id")
    ap.add_argument("--expected-registry-sha256", default=None)

    ap.add_argument("--upload-so", type=Path, default=None)
    ap.add_argument("--upload-keypair", type=Path, default=None)
    ap.add_argument("--upload-program", default=None, help="Reuse an existing immutable upload program id")
    ap.add_argument("--expected-upload-sha256", default=None)

    ap.add_argument("--write-retries", type=int, default=5)
    ap.add_argument("--skip-version-check", action="store_true")
    ap.add_argument("--no-finalise-verifier", action="store_true", help="Diagnostic only: leave verifier upgradeable")
    ap.add_argument("--no-finalise-registry", action="store_true", help="Diagnostic only: leave registry upgradeable")
    ap.add_argument("--no-finalise-upload", action="store_true", help="Diagnostic only: leave upload upgradeable")
    ap.add_argument("--with-cu-price", type=int, default=None)
    return ap.parse_args()


def main() -> None:
    args = parse_args()
    solana_bin = str(args.agave_bin / "solana")
    keygen_bin = str(args.agave_bin / "solana-keygen")

    if not args.skip_version_check:
        ver_out = run_cmd([solana_bin, "--version"]).stdout.strip()
        parts = ver_out.split()
        if len(parts) < 2 or parts[1] != "4.4.2":
            raise SystemExit(f"Expected solana-cli 4.4.2, got: {ver_out}")

    parsed_rpc = urllib.parse.urlparse(args.rpc_url)
    if (parsed_rpc.hostname not in ("127.0.0.1", "localhost", "::1")) and not args.allow_devnet:
        raise SystemExit(
            f"REFUSING non-loopback RPC host {parsed_rpc.hostname!r}: local-validator-only by default (pass --allow-devnet for devnet)."
        )
    genesis = rpc_call(args.rpc_url, "getGenesisHash")
    if genesis == MAINNET_GENESIS:
        raise SystemExit("REFUSING deployment on mainnet!")
    if genesis == DEVNET_GENESIS and not args.allow_devnet:
        raise SystemExit("REFUSING deployment on devnet without --allow-devnet!")

    # Validate registry/upload deploy-vs-reuse flags
    deploy_registry = args.registry_program is None
    if deploy_registry and (args.registry_so is None or args.registry_keypair is None):
        raise SystemExit("Supply either --registry-program or both --registry-so and --registry-keypair")
    deploy_upload = args.upload_program is None
    if deploy_upload and (args.upload_so is None or args.upload_keypair is None):
        raise SystemExit("Supply either --upload-program or both --upload-so and --upload-keypair")

    auth_kp = args.authority_keypair.resolve()
    payer_kp = (args.payer_keypair or auth_kp).resolve()
    auth_pk = run_cmd([keygen_bin, "pubkey", str(auth_kp)]).stdout.strip()
    payer_pk = run_cmd([keygen_bin, "pubkey", str(payer_kp)]).stdout.strip()

    args.buffer_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(args.buffer_dir, 0o700)

    if args.ledger.exists():
        ledger = json.loads(args.ledger.read_text())
    else:
        ledger = {
            "meta": {
                "created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                "genesis_hash": genesis,
                "authority": auth_pk,
                "payer": payer_pk,
                "authority_balance_start": get_balance(args.rpc_url, auth_pk),
                "payer_balance_start": get_balance(args.rpc_url, payer_pk),
            },
            "programs": [],
            "buffers": [],
            "accounts": [],
            "transactions": [],
            "recovery": None,
        }
        save_json_atomic(args.ledger, ledger)

    plan: list[dict[str, Any]] = []
    if deploy_registry:
        plan.append({
            "name": "aspis_registry",
            "so": args.registry_so.resolve(),
            "keypair": args.registry_keypair.resolve(),
            "expected_sha256": args.expected_registry_sha256,
            "finalise": not args.no_finalise_registry,
        })
    if deploy_upload:
        plan.append({
            "name": "aspis_upload",
            "so": args.upload_so.resolve(),
            "keypair": args.upload_keypair.resolve(),
            "expected_sha256": args.expected_upload_sha256,
            "finalise": not args.no_finalise_upload,
        })
    plan.append({
        "name": "aspis_pool",
        "so": args.pool_so.resolve(),
        "keypair": args.pool_keypair.resolve(),
        "expected_sha256": args.expected_pool_sha256,
        "finalise": False,  # V1 policy: Pool retains upgrade authority
    })
    plan.append({
        "name": "aspis_r1_cost_probe_program",
        "so": args.verifier_so.resolve(),
        "keypair": args.verifier_keypair.resolve(),
        "expected_sha256": args.expected_verifier_sha256,
        "finalise": not args.no_finalise_verifier,
    })

    # Pre-flight verify all ELFs before submitting any transaction
    for item in plan:
        size = check_sbpfv3_elf(item["so"])
        digest = sha256_file(item["so"])
        if item["expected_sha256"] and digest != item["expected_sha256"].lower():
            raise SystemExit(
                f"ELF SHA-256 mismatch for {item['name']}: got {digest}, expected {item['expected_sha256']}"
            )
        item["bytes"] = size
        item["sha256"] = digest
        item["program_id"] = run_cmd([keygen_bin, "pubkey", str(item["keypair"])]).stdout.strip()
        log(f"Pre-flight OK {item['name']}: id={item['program_id']} bytes={size} sha256={digest[:16]}.. finalise={item['finalise']}")

    # Check reused programs exist and are immutable
    reused: dict[str, dict[str, Any]] = {}
    for name, pid, exp_sha in (
        ("aspis_registry", args.registry_program, args.expected_registry_sha256),
        ("aspis_upload", args.upload_program, args.expected_upload_sha256),
    ):
        if pid is None:
            continue
        pd_addr, auth, digest = get_programdata_info(args.rpc_url, pid)
        if auth is not None:
            raise SystemExit(f"Reused program {name} ({pid}) is not immutable (authority={auth})")
        if exp_sha and digest != exp_sha.lower():
            raise SystemExit(f"Reused program {name} ({pid}) hash mismatch: got {digest}, expected {exp_sha}")
        reused[name] = {
            "program_id": pid,
            "programdata_address": pd_addr,
            "upgrade_authority": None,
            "sha256": digest,
            "reused": True,
        }
        log(f"Reused immutable {name}: id={pid} sha256={digest[:16]}..")

    extra_fee = ["--with-compute-unit-price", str(args.with_cu_price)] if args.with_cu_price is not None else []
    manifest_programs: dict[str, Any] = dict(reused)

    for item in plan:
        name = item["name"]
        so_path: Path = item["so"]
        prog_kp: Path = item["keypair"]
        prog_id = item["program_id"]
        elf_len = item["bytes"]
        buf_kp = args.buffer_dir / f"buffer-{name}.json"
        if not buf_kp.exists():
            run_cmd([keygen_bin, "new", "--no-bip39-passphrase", "--silent", "-o", str(buf_kp)])
            os.chmod(buf_kp, 0o600)
        buf_pk = run_cmd([keygen_bin, "pubkey", str(buf_kp)]).stdout.strip()

        buf_rent = get_rent_min(args.rpc_url, LOADER_V3_BUFFER_HEADER + elf_len)
        prog_rent = get_rent_min(args.rpc_url, 36)
        pd_rent = get_rent_min(args.rpc_url, LOADER_V3_PROGRAMDATA_HEADER + elf_len)

        # Record buffer BEFORE write-buffer so crashes are recoverable
        buf_rec = {
            "name": name,
            "address": buf_pk,
            "keypair_path": str(buf_kp),
            "rent_lamports": buf_rent,
            "status": "writing",
        }
        ledger["buffers"].append(buf_rec)
        save_json_atomic(args.ledger, ledger)

        log(f"Writing buffer {buf_pk} for {name} ({elf_len} B, max-len={elf_len})...")
        wrote = False
        for attempt in range(1, args.write_retries + 1):
            proc = run_cmd(
                [
                    solana_bin, "-u", args.rpc_url, "program", "write-buffer",
                    str(so_path),
                    "--buffer", str(buf_kp),
                    "--keypair", str(payer_kp),
                    "--buffer-authority", str(auth_kp),
                    "--max-len", str(elf_len),
                    *extra_fee,
                ],
                check=False,
            )
            if proc.returncode == 0:
                wrote = True
                break
            log(f"write-buffer attempt {attempt}/{args.write_retries} failed for {name}; retrying on same buffer")
            time.sleep(2 if genesis not in (DEVNET_GENESIS, MAINNET_GENESIS) else 15)
        if not wrote:
            buf_rec["status"] = "open_failed"
            save_json_atomic(args.ledger, ledger)
            raise SystemExit(f"write-buffer failed for {name}; buffer {buf_pk} recorded for recovery")

        log(f"Deploying {name} ({prog_id}) from buffer {buf_pk}...")
        run_cmd([
            solana_bin, "-u", args.rpc_url, "program", "deploy",
            "--buffer", str(buf_kp),
            "--program-id", str(prog_kp),
            "--keypair", str(payer_kp),
            "--upgrade-authority", str(auth_kp),
            "--max-len", str(elf_len),
            *extra_fee,
        ])
        buf_rec["status"] = "consumed_by_deploy"
        save_json_atomic(args.ledger, ledger)

        if item["finalise"]:
            log(f"Finalising {name} ({prog_id}) as immutable...")
            run_cmd([
                solana_bin, "-u", args.rpc_url, "program", "set-upgrade-authority",
                prog_id, "--final",
                "--upgrade-authority", str(auth_kp),
                "--keypair", str(payer_kp),
            ])

        # Verify on-chain dump SHA-256 and upgrade authority
        with tempfile.TemporaryDirectory() as td:
            dump_path = Path(td) / f"{name}.so"
            run_cmd([solana_bin, "-u", args.rpc_url, "program", "dump", prog_id, str(dump_path)])
            dump_sha = sha256_file(dump_path)
        if dump_sha != item["sha256"]:
            raise SystemExit(f"On-chain dump SHA-256 mismatch for {name}: got {dump_sha}, expected {item['sha256']}")

        pd_addr, onchain_auth, pd_sha = get_programdata_info(args.rpc_url, prog_id)
        if pd_sha != item["sha256"]:
            raise SystemExit(f"ProgramData payload SHA-256 mismatch for {name}: got {pd_sha}, expected {item['sha256']}")
        expected_auth = None if item["finalise"] else auth_pk
        if onchain_auth != expected_auth:
            raise SystemExit(f"Upgrade authority mismatch for {name}: got {onchain_auth}, expected {expected_auth}")

        prog_rec = {
            "name": name,
            "program_id": prog_id,
            "programdata_address": pd_addr,
            "elf_bytes": elf_len,
            "sha256": item["sha256"],
            "program_rent_lamports": prog_rent,
            "programdata_rent_lamports": pd_rent,
            "upgrade_authority": onchain_auth,
            "immutable": item["finalise"],
            "recoverable": not item["finalise"],
            "status": "immutable_locked" if item["finalise"] else "deployed_upgradeable",
        }
        ledger["programs"].append(prog_rec)
        manifest_programs[name] = prog_rec
        save_json_atomic(args.ledger, ledger)
        log(f"Verified {name}: pd={pd_addr} sha256={dump_sha[:16]}.. upgradeAuthority={onchain_auth}")

    manifest = {
        "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "genesis_hash": genesis,
        "authority": auth_pk,
        "payer": payer_pk,
        "programs": manifest_programs,
        "authority_balance_after": get_balance(args.rpc_url, auth_pk),
        "payer_balance_after": get_balance(args.rpc_url, payer_pk),
    }
    save_json_atomic(args.out_manifest, manifest)
    log(f"Deploy complete; manifest written to {args.out_manifest}")


if __name__ == "__main__":
    main()
