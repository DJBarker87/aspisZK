#!/usr/bin/env python3
"""Check that every definition and theorem statement in docs/v2-128/lean436/Priv/
matches its counterpart in docs/v2-128/lean/, allowing only:
  1. `import X` -> `import Priv.X` (and `import Compat.PMFUniform`)
  2. Explicitly listed namespace changes (e.g. `PMF.uniformOfFintype` -> `uniformOfFintype`)
  3. Proof-only changes after `:=` on theorems/lemmas/instances.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_statements as cs

NEW_FILES = {"Priv/V2GeomLink", "Priv/PrivAudit"}
ALLOWED_NS_SUBS = [
    ("PMF.uniformOfFintype", "uniformOfFintype"),
]


def strip_imports(text: str) -> str:
    return "\n".join(
        l for l in text.splitlines() if not re.match(r"^import\s+", l)
    )


def normalize_ns(stmt: str) -> tuple[str, list[tuple[str, str]]]:
    used = []
    out = stmt
    for old, new in ALLOWED_NS_SUBS:
        if old in out:
            out = out.replace(old, new)
            used.append((old, new))
    return out, used


def main() -> int:
    priv_dir = Path(__file__).resolve().parent
    orig_root = priv_dir.parent.parent / "lean"
    mods = [
        l.strip()
        for l in (priv_dir / "modules.txt").read_text().splitlines()
        if l.strip() and l.strip() not in NEW_FILES
    ]

    body_identical = 0
    proof_only_files = []
    ns_changed_stmts = []
    mismatches = []
    total_defs = 0
    total_thms = 0
    total_insts = 0

    for mod in mods:
        assert mod.startswith("Priv/"), mod
        orig_rel = Path(mod[len("Priv/"):] + ".lean")
        orig_path = orig_root / orig_rel
        port_path = priv_dir.parent / (mod + ".lean")
        orig_text = orig_path.read_text()
        port_text = port_path.read_text()

        orig_blocks = cs.split_top_level(orig_text)
        port_blocks = cs.split_top_level(port_text)

        for kind, _ in port_blocks:
            if kind in ("theorem", "lemma"):
                total_thms += 1
            elif kind == "instance":
                total_insts += 1
            elif kind != "scope":
                total_defs += 1

        if strip_imports(orig_text) == strip_imports(port_text):
            body_identical += 1
            continue

        if len(orig_blocks) != len(port_blocks):
            mismatches.append(
                f"{orig_rel}: top-level item count differs ({len(orig_blocks)} vs {len(port_blocks)})"
            )
            continue

        file_ok = True
        for idx, ((okind, ob), (pkind, pb)) in enumerate(zip(orig_blocks, port_blocks)):
            if okind != pkind:
                mismatches.append(f"{orig_rel} item {idx}: kind {okind} vs {pkind}")
                file_ok = False
                break
            ostmt = cs.extract_statement(okind, ob)
            pstmt = cs.extract_statement(pkind, pb)
            if ostmt != pstmt:
                ostmt_norm, used = normalize_ns(ostmt)
                if ostmt_norm == pstmt and used:
                    ns_changed_stmts.append((str(orig_rel), idx, okind, used, ostmt.splitlines()[0]))
                else:
                    mismatches.append(
                        f"{orig_rel} item {idx} ({okind}): statement/definition differs:\n"
                        f"--- lean/{orig_rel}\n{ostmt}\n+++ lean436/{mod}.lean\n{pstmt}"
                    )
                    file_ok = False
                    break

        if file_ok:
            proof_only_files.append(str(orig_rel))

    print(f"Checked {len(mods)} ported privacy modules:")
    print(f"  Import-only changed (body byte-identical): {body_identical}")
    print(f"  Proof/ns changed files: {len(proof_only_files)}")
    for f in proof_only_files:
        print(f"    - {f}")
    print(f"  Namespace-adjusted statements: {len(ns_changed_stmts)}")
    for item in ns_changed_stmts:
        print(f"    - {item}")
    print(f"  Total definitions verified: {total_defs}")
    print(f"  Total theorem/lemma statements verified: {total_thms}")
    print(f"  Total instance signatures verified: {total_insts}")
    if mismatches:
        print(f"\nSTATEMENT/DEFINITION MISMATCHES ({len(mismatches)}):")
        for m in mismatches:
            print(m)
        return 1
    print("\nALL DEFINITIONS AND THEOREM STATEMENTS MATCH.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
