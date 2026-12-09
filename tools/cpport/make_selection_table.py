#!/usr/bin/env python3
"""Generate build/proofs/selection/SELECTION-COMPLETENESS-LINK.tsv for the green groups.

Columns match SELECTION-COMPLETENESS-DELTA.tsv:
  module, rule, source_path, commit, sha256, from, tip_path
"""
import argparse
import csv
import hashlib
import pathlib

REPO = pathlib.Path(__file__).resolve().parents[2]
RPL = REPO / "proofs/completeness/real-prover-link"
OUT = REPO / "build/proofs/selection/SELECTION-COMPLETENESS-LINK.tsv"

def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

PORT2 = set((REPO / "tools/cpport/cpport2_modules.txt").read_text().split()) if (REPO / "tools/cpport/cpport2_modules.txt").is_file() else set()

PORT3 = set((REPO / "tools/cpport/cpport3_modules.txt").read_text().split()) if (REPO / "tools/cpport/cpport3_modules.txt").is_file() else set()

PORT4 = set((REPO / "tools/cpport/cpport4_modules.txt").read_text().split()) if (REPO / "tools/cpport/cpport4_modules.txt").is_file() else set()

def group_meta(mod: str):
    if mod == "CpAlignFinalAdopted":
        return ("completeness-link", "(new module, written in the tree by cp-port2)", "-", "cp-port2-new")
    if mod in PORT4:
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "689d4f836ee", "cp-port4")
    if mod in PORT3:
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "066be3a8546", "cp-port3")
    if mod in PORT2:
        if mod == "CpAlignFoldedPadEq":
            return ("completeness-link", "(new module, written in the tree by cp-port2)", "-", "cp-port2-new")
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "bd8b060fd08", "cp-port2")
    if mod.startswith("CpLink"):
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "7bd251e73bf", "cp-link-port")
    if mod.startswith("CpVerif"):
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "f2dfeb44ece", "cp-verif-port")
    if mod.startswith("CpRows"):
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "f2dfeb44ece", "cp-rows-port")
    if mod.startswith("CpTrace"):
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "7bd251e73bf", "cp-trace-port")
    if mod.startswith("AspisTraceLink"):
        return ("completeness-link", f"docs/research/future-version/lean/refine/{mod}.lean", "b2ca2b5b3ee", "cp-tracelink-port")
    if mod.startswith("CpAlign"):
        return ("completeness-link", f"evidence/r2l-pin3-20261202/lean-cp/{mod}.lean", "7bd251e73bf", "cp-align-port")
    if mod.startswith("AspisRefusalTransport"):
        return ("completeness-link", f"docs/research/future-version/lean/refine/cpt/{mod}.lean", "ea7a000cfaf", "cptransport-v2")
    raise SystemExit(f"unknown module group: {mod}")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(OUT))
    args = ap.parse_args()

    files = sorted(RPL.glob("*.lean"), key=lambda p: p.stem)
    out_p = pathlib.Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    with out_p.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["module", "rule", "source_path", "commit", "sha256", "from", "tip_path"])
        for fp in files:
            mod = fp.stem
            rule, src_path, commit, frm = group_meta(mod)
            tip_path = str(fp.relative_to(REPO))
            w.writerow([mod, rule, src_path, commit, sha256_file(fp), frm, tip_path])
    print(f"wrote {len(files)} rows to {out_p}")

if __name__ == "__main__":
    main()
