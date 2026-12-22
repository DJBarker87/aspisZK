#!/usr/bin/env python3
"""Read all four Aspis V2 programs and the Registry V2 state at one slot.

Ports V1 ``review/authorities.py`` for Aspis V2-PIN-5R with full runtime
parameterisation: no program ids, RPC URLs, keypair paths, or host details are
hardcoded.

Checks:
  1. All four Loader V3 program accounts and their ProgramData accounts are
     consistent across two reads (no concurrent upgrade mid-audit).
  2. Each ProgramData header encodes a valid option byte (0 or 1) and ELF
     magic at byte offset 45, and SHA-256(programData[45:]) matches the
     expected build manifest hash (when supplied via --expected-hashes).
  3. Immutability policy: verifier, registry, and upload MUST have
     upgradeAuthority == null (unless --allow-upgradeable is passed for
     diagnostic inspection); pool retains its upgrade authority matching V1.
  4. Pool master account is owned by the pool program and starts with b"ASM8".
  5. Registry V2 account (256 bytes, b"ASR2\\x03") and active entry account
     (320 bytes, b"ASE2\\x03") match the pool master, verifier program,
     verifier ProgramData address, verifier ELF SHA-256, registry ProgramData
     address, registry ELF SHA-256, Loader V3 id, immutable deployment mode,
     reserved zero bytes, policy binding, and frozen registry flag/authority.
  6. When --snapshot is supplied, compares every field against the archived
     authorities.json snapshot and exits non-zero on any mismatch.
"""
from __future__ import annotations

import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import urllib.request
from typing import Any

LOADER = "BPFLoaderUpgradeab1e11111111111111111111111"
PROGRAMDATA_HEADER = 45
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

MASTER_MAGIC = b"ASM8"
REGISTRY_V1_PREFIX = b"ASRG\x02"
REGISTRY_V1_BYTES = 128
ENTRY_V1_PREFIX = b"ASRE\x02"
ENTRY_V1_BYTES = 192

REGISTRY_V2_PREFIX = b"ASR2\x03"
REGISTRY_V2_BYTES = 256
REGISTRY_FLAG_IMMUTABLE = 0x02
DEPLOYMENT_MODE_IMMUTABLE_LOADER_V3 = 1

ENTRY_V2_PREFIX = b"ASE2\x03"
ENTRY_V2_BYTES = 320
ENTRY_STATUS_ACTIVE = 1

IMMUTABLE_REQUIRED = (
    "aspis_r1_cost_probe_program",
    "aspis_registry",
    "aspis_upload",
)


def b58encode(raw: bytes) -> str:
    n = int.from_bytes(raw, "big")
    out = ""
    while n:
        n, rem = divmod(n, 58)
        out = B58[rem] + out
    return "1" * (len(raw) - len(raw.lstrip(b"\x00"))) + out


def rpc_multiple_accounts(url: str, keys: list[str], commitment: str) -> tuple[int, dict[str, Any]]:
    body = json.dumps({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "getMultipleAccounts",
        "params": [keys, {"encoding": "base64", "commitment": commitment}],
    }).encode()
    req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        payload = json.load(resp)
    if payload.get("error") is not None:
        raise SystemExit(f"RPC error: {payload['error']}")
    result = payload["result"]
    slot = int(result["context"]["slot"])
    values = result["value"]
    if len(values) != len(keys):
        raise SystemExit("RPC returned unexpected account count")
    return slot, dict(zip(keys, values, strict=True))


def read_account(rows: dict[str, Any], key: str, owner: str, prefix: bytes, executable: bool = False) -> bytes:
    row = rows.get(key)
    if not row or row.get("owner") != owner or bool(row.get("executable")) != executable:
        raise SystemExit(f"Unexpected account state for {key}")
    data = base64.b64decode(row["data"][0], validate=True)
    if not data.startswith(prefix):
        raise SystemExit(f"Unexpected data prefix for {key}")
    return data


def read_programdata_pointer(rows: dict[str, Any], key: str) -> str:
    data = read_account(rows, key, LOADER, b"\x02\x00\x00\x00", executable=True)
    if len(data) != 36:
        raise SystemExit(f"Unexpected Loader V3 Program account length ({len(data)}) for {key}")
    return b58encode(data[4:36])


def load_expected_hashes(path: Path | None) -> dict[str, str]:
    if path is None:
        return {}
    raw = path.read_text().strip()
    if raw.startswith("{"):
        data = json.loads(raw)
        if isinstance(data, dict):
            return {str(k): str(v).lower() for k, v in data.items()}
    out: dict[str, str] = {}
    for line in raw.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) >= 2:
            digest = parts[0].lower()
            name = Path(parts[-1]).stem
            out[name] = digest
    return out


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Verify Aspis V2 program authorities and Registry V2 state")
    ap.add_argument("--rpc-url", required=True, help="Solana JSON-RPC endpoint URL")
    ap.add_argument("--commitment", default="finalized", choices=("finalized", "confirmed"))
    ap.add_argument("--pool-program", required=True, help="Pool program id")
    ap.add_argument("--verifier-program", required=True, help="Verifier program id")
    ap.add_argument("--registry-program", required=True, help="Registry program id")
    ap.add_argument("--upload-program", required=True, help="Upload program id")
    ap.add_argument("--master", required=True, help="Pool master PDA address")
    ap.add_argument("--registry-account", required=True, help="Registry V2 PDA address (ASR2)")
    ap.add_argument("--entry-account", required=True, help="Registry V2 verifier entry PDA address (ASE2)")
    ap.add_argument("--expected-hashes", type=Path, default=None, help="JSON map or sha256sum file of expected ELF hashes")
    ap.add_argument("--snapshot", type=Path, default=None, help="Existing authorities.json snapshot to compare against")
    ap.add_argument("--write-snapshot", type=Path, default=None, help="Write resulting report JSON to this path")
    ap.add_argument("--allow-upgradeable", action="store_true", help="Do not fail if verifier/registry/upload retain authority")
    ap.add_argument("--allow-unfrozen-registry", action="store_true", help="Do not fail if registry authority is non-null")
    ap.add_argument("--require-pool-authority", default=None, help="Fail unless aspis_pool upgradeAuthority equals this pubkey")
    ap.add_argument("--require-all-upgrade-authority", default=None, help="Fail unless all four programs have upgradeAuthority equal to this pubkey")
    ap.add_argument("--registry-v1", action="store_true", help="Verify Registry V1 (ASRG\\x02 128 B / ASRE\\x02 192 B) instead of Registry V2")
    return ap.parse_args()


def main() -> None:
    args = parse_args()
    programs = {
        "aspis_pool": args.pool_program,
        "aspis_r1_cost_probe_program": args.verifier_program,
        "aspis_registry": args.registry_program,
        "aspis_upload": args.upload_program,
    }
    expected_hashes = load_expected_hashes(args.expected_hashes)
    snapshot = json.loads(args.snapshot.read_text()) if args.snapshot is not None else None

    keys = list(programs.values())
    _, initial = rpc_multiple_accounts(args.rpc_url, keys, args.commitment)
    pointers = [read_programdata_pointer(initial, key) for key in keys]

    slot, rows = rpc_multiple_accounts(
        args.rpc_url,
        keys + pointers + [args.registry_account, args.entry_account, args.master],
        args.commitment,
    )

    report: dict[str, Any] = {
        "utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "slot": slot,
        "programs": {},
        "registry": {},
    }
    mismatches: list[str] = []

    for (name, key), pointer in zip(programs.items(), pointers, strict=True):
        if read_programdata_pointer(rows, key) != pointer:
            raise SystemExit(f"ProgramData changed between reads for {name} ({key})")
        data = read_account(rows, pointer, LOADER, b"\x03\x00\x00\x00", executable=False)
        if len(data) <= PROGRAMDATA_HEADER or data[12] not in (0, 1) or data[45:49] != b"\x7fELF":
            raise SystemExit(f"Invalid ProgramData layout for {name} ({pointer})")
        digest = hashlib.sha256(data[PROGRAMDATA_HEADER:]).hexdigest()
        upgrade_authority = b58encode(data[13:45]) if data[12] == 1 else None
        deployed = int.from_bytes(data[4:12], "little")

        if name in expected_hashes and digest != expected_hashes[name]:
            mismatches.append(f"{name} build hash (got {digest}, expected {expected_hashes[name]})")
        if name in IMMUTABLE_REQUIRED and upgrade_authority is not None and not args.allow_upgradeable:
            mismatches.append(f"{name} is not immutable (upgradeAuthority={upgrade_authority})")
        if args.require_all_upgrade_authority is not None:
            if upgrade_authority != args.require_all_upgrade_authority:
                mismatches.append(
                    f"{name} authority (got {upgrade_authority}, expected {args.require_all_upgrade_authority})"
                )
        if name == "aspis_pool" and args.require_pool_authority is not None:
            if upgrade_authority != args.require_pool_authority:
                mismatches.append(
                    f"aspis_pool authority (got {upgrade_authority}, expected {args.require_pool_authority})"
                )

        report["programs"][name] = {
            "program": key,
            "programData": pointer,
            "deployed": deployed,
            "upgradeAuthority": upgrade_authority,
            "sha256": digest,
        }

    # Verify Pool master account
    read_account(rows, args.master, programs["aspis_pool"], MASTER_MAGIC, executable=False)

    if args.registry_v1:
        # Verify Registry V1 account (ASRG\x02, 128 bytes)
        reg = read_account(rows, args.registry_account, programs["aspis_registry"], REGISTRY_V1_PREFIX, executable=False)
        if len(reg) != REGISTRY_V1_BYTES:
            raise SystemExit(f"Unexpected registry V1 length {len(reg)} (expected {REGISTRY_V1_BYTES})")
        reg_flags = reg[5]
        reg_pool = b58encode(reg[8:40])
        reg_auth_raw = reg[40:72]
        reg_policy = reg[72:104]
        reg_reserved0 = reg[7]
        reg_reserved = reg[120:128]
        reg_immutable_flag = bool(reg_flags & REGISTRY_FLAG_IMMUTABLE)
        reg_auth_is_zero = reg_auth_raw == bytes(32)
        if (
            reg_pool != args.master
            or reg_reserved0 != 0
            or reg_reserved != bytes(8)
            or reg_immutable_flag != reg_auth_is_zero
        ):
            raise SystemExit("Unexpected Registry V1 account fields")
        reg_authority = None if reg_immutable_flag else b58encode(reg_auth_raw)
        if reg_authority is not None and not args.allow_unfrozen_registry:
            mismatches.append(f"registry V1 account is not frozen (authority={reg_authority})")

        # Verify Registry V1 verifier entry account (ASRE\x02, 192 bytes)
        item = read_account(rows, args.entry_account, programs["aspis_registry"], ENTRY_V1_PREFIX, executable=False)
        if len(item) != ENTRY_V1_BYTES:
            raise SystemExit(f"Unexpected entry V1 length {len(item)} (expected {ENTRY_V1_BYTES})")
        item_status = item[5]
        item_pool = b58encode(item[8:40])
        item_verifier = b58encode(item[40:72])
        item_policy = item[152:184]
        item_reserved = item[184:192]
        if (
            item_status != ENTRY_STATUS_ACTIVE
            or item_pool != args.master
            or item_verifier != programs["aspis_r1_cost_probe_program"]
            or item_policy != reg_policy
            or item_reserved != bytes(8)
        ):
            raise SystemExit("Unexpected Registry V1 verifier entry fields")

        report["registry"] = {
            "version": 1,
            "account": args.registry_account,
            "pool": args.master,
            "entry": args.entry_account,
            "authority": reg_authority,
            "policy_binding_hex": reg_policy.hex(),
            "profile_binding_hex": item[72:104].hex(),
            "release_binding_hex": item[104:136].hex(),
            "statement_version": item[6],
        }
    else:
        # Verify Registry V2 account (ASR2\x03, 256 bytes)
        reg = read_account(rows, args.registry_account, programs["aspis_registry"], REGISTRY_V2_PREFIX, executable=False)
        if len(reg) != REGISTRY_V2_BYTES:
            raise SystemExit(f"Unexpected registry V2 length {len(reg)} (expected {REGISTRY_V2_BYTES})")
        reg_flags = reg[5]
        reg_mode = reg[6]
        reg_pool = b58encode(reg[8:40])
        reg_auth_raw = reg[40:72]
        reg_policy = reg[72:104]
        reg_prog = b58encode(reg[120:152])
        reg_loader = b58encode(reg[152:184])
        reg_pd = b58encode(reg[184:216])
        reg_exec_hash = reg[216:248].hex()
        reg_reserved = reg[249:256]

        reg_immutable_flag = bool(reg_flags & REGISTRY_FLAG_IMMUTABLE)
        reg_auth_is_zero = reg_auth_raw == bytes(32)
        if (
            reg_mode != DEPLOYMENT_MODE_IMMUTABLE_LOADER_V3
            or reg_pool != args.master
            or reg_prog != programs["aspis_registry"]
            or reg_loader != LOADER
            or reg_pd != report["programs"]["aspis_registry"]["programData"]
            or reg_exec_hash != report["programs"]["aspis_registry"]["sha256"]
            or reg_immutable_flag != reg_auth_is_zero
            or reg_reserved != bytes(7)
        ):
            raise SystemExit("Unexpected Registry V2 account fields")
        reg_authority = None if reg_immutable_flag else b58encode(reg_auth_raw)
        if reg_authority is not None and not args.allow_unfrozen_registry:
            mismatches.append(f"registry account is not frozen (authority={reg_authority})")

        # Verify Registry V2 verifier entry account (ASE2\x03, 320 bytes)
        item = read_account(rows, args.entry_account, programs["aspis_registry"], ENTRY_V2_PREFIX, executable=False)
        if len(item) != ENTRY_V2_BYTES:
            raise SystemExit(f"Unexpected entry V2 length {len(item)} (expected {ENTRY_V2_BYTES})")
        item_status = item[5]
        item_mode = item[7]
        item_pool = b58encode(item[8:40])
        item_verifier = b58encode(item[40:72])
        item_loader = b58encode(item[136:168])
        item_pd = b58encode(item[168:200])
        item_exec_hash = item[200:232].hex()
        item_expected_auth = item[232:264]
        item_policy = item[280:312]
        item_reserved = item[314:320]

        if (
            item_status != ENTRY_STATUS_ACTIVE
            or item_mode != DEPLOYMENT_MODE_IMMUTABLE_LOADER_V3
            or item_pool != args.master
            or item_verifier != programs["aspis_r1_cost_probe_program"]
            or item_loader != LOADER
            or item_pd != report["programs"]["aspis_r1_cost_probe_program"]["programData"]
            or item_exec_hash != report["programs"]["aspis_r1_cost_probe_program"]["sha256"]
            or item_expected_auth != bytes(32)
            or item_policy != reg_policy
            or item_reserved != bytes(6)
        ):
            raise SystemExit("Unexpected Registry V2 verifier entry fields")

        report["registry"] = {
            "account": args.registry_account,
            "pool": args.master,
            "entry": args.entry_account,
            "authority": reg_authority,
        }

    if snapshot is not None:
        for name, details in report["programs"].items():
            if name not in snapshot.get("programs", {}) or details != snapshot["programs"][name]:
                mismatches.append(f"{name} deployment differs from snapshot")
        if report["registry"] != snapshot.get("registry"):
            mismatches.append("registry account differs from snapshot")

    if args.write_snapshot is not None:
        if mismatches:
            raise SystemExit("Refusing to write snapshot with mismatches: " + ", ".join(mismatches))
        args.write_snapshot.parent.mkdir(parents=True, exist_ok=True)
        args.write_snapshot.write_text(json.dumps(report, indent=2) + "\n")

    print(json.dumps(report, indent=2))
    if mismatches:
        raise SystemExit("FAILED: " + ", ".join(mismatches))


if __name__ == "__main__":
    main()
