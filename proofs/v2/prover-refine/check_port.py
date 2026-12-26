#!/usr/bin/env python3
"""Verify that every ported privacy-model module in docs/v2-128/prover-refine/
has byte-identical definitions and theorem statements to docs/v2-128/lean/,
and emit SHA-256 hashes for both trees."""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lean436"))
from check_statements import extract_statement, split_top_level


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    orig_root = HERE.parent / "lean"
    mods = [l.strip() for l in (HERE / "ported_modules.txt").read_text().splitlines() if l.strip()]

    identical_files = 0
    proof_only_files = []
    mismatches = []
    total_defs = 0
    total_thms = 0
    total_insts = 0
    rows = []

    for mod in mods:
        rel = Path(mod + ".lean")
        orig_bytes = (orig_root / rel).read_bytes()
        port_bytes = (HERE / rel).read_bytes()
        orig_blocks = split_top_level(orig_bytes.decode())
        port_blocks = split_top_level(port_bytes.decode())

        for kind, _ in port_blocks:
            if kind in ("theorem", "lemma"):
                total_thms += 1
            elif kind == "instance":
                total_insts += 1
            elif kind != "scope":
                total_defs += 1

        status = "verbatim"
        if orig_bytes == port_bytes:
            identical_files += 1
        else:
            status = "proof-adapted"
            if len(orig_blocks) != len(port_blocks):
                mismatches.append(f"{rel}: item count differs ({len(orig_blocks)} vs {len(port_blocks)})")
                status = "MISMATCH"
            else:
                file_ok = True
                for idx, ((okind, ob), (pkind, pb)) in enumerate(zip(orig_blocks, port_blocks)):
                    if okind != pkind:
                        mismatches.append(f"{rel} item {idx}: kind {okind} vs {pkind}")
                        file_ok = False
                        break
                    ostmt = extract_statement(okind, ob)
                    pstmt = extract_statement(pkind, pb)
                    if ostmt != pstmt:
                        mismatches.append(
                            f"{rel} item {idx} ({okind}): statement differs:\n"
                            f"--- lean/{rel}\n{ostmt}\n+++ prover-refine/{rel}\n{pstmt}"
                        )
                        file_ok = False
                        break
                if file_ok:
                    proof_only_files.append(str(rel))
                else:
                    status = "MISMATCH"

        rows.append((str(rel), status, sha256_bytes(orig_bytes), sha256_bytes(port_bytes)))

    print("module\tstatus\tlean432_sha256\tlean436_sha256")
    for r in rows:
        print("\t".join(r))
    print()
    print(f"Checked {len(mods)} ported modules:")
    print(f"  Byte-identical files: {identical_files}")
    print(f"  Proof-only adapted files: {len(proof_only_files)} ({', '.join(proof_only_files)})")
    print(f"  Definitions verified byte-identical: {total_defs}")
    print(f"  Theorem/lemma statements verified byte-identical: {total_thms}")
    print(f"  Instance signatures verified byte-identical: {total_insts}")
    if mismatches:
        print(f"\nMISMATCHES ({len(mismatches)}):")
        for m in mismatches:
            print(m)
        return 1
    print("ALL PORTED DEFINITIONS AND THEOREM STATEMENTS ARE BYTE-IDENTICAL.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
