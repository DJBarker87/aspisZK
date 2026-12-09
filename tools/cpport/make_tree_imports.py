#!/usr/bin/env python3
"""Build a JSON map {module: [project_imports]} for all Lean modules in this unified tree.

Applies SELECTION.tsv plus all overlay tables (PINSTEP, RELEASE-DELTA, COMPLETENESS-DELTA,
PQ-CHANGES) plus proofs/completeness/real-prover-link/*.lean so cpport_env_check.py has
exact import metadata for every root on the build host.
"""
import csv
import json
import pathlib
import re
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "Lake",
}

def parse_imports(path: pathlib.Path):
    out, depth = [], 0
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        t = line.strip()
        if depth or t.startswith("/-"):
            depth = max(0, depth + t.count("/-") - t.count("-/"))
            continue
        if not t or t.startswith("--") or t in ("module", "prelude"):
            continue
        m = re.match(r"(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", t)
        if not m:
            break
        if m.group(1).split(".")[0] not in EXT_PREFIXES:
            out.append(m.group(1))
    return out

def main():
    repo = pathlib.Path(sys.argv[1]).resolve()
    out_path = pathlib.Path(sys.argv[2]).resolve()
    mod_to_file = {}

    sel_dir = repo / "build/proofs/selection"
    tables = [
        ("SELECTION.tsv", "tip_path"),
        ("SELECTION-PINSTEP-CHANGES.tsv", "tip_path"),
        ("SELECTION-RELEASE-DELTA.tsv", "tip_path"),
        ("SELECTION-COMPLETENESS-DELTA.tsv", "tip_path"),
        ("SELECTION-PQ-CHANGES.tsv", "tip_path"),
    ]
    for name, col in tables:
        p = sel_dir / name
        if not p.is_file():
            continue
        with p.open(encoding="utf-8") as f:
            for r in csv.DictReader(f, delimiter="\t"):
                mod = r.get("module", "").strip()
                tp = (r.get(col) or r.get("source_path") or "").strip()
                if mod and tp:
                    fp = repo / tp
                    if fp.is_file():
                        mod_to_file[mod] = fp

    # Always include everything under proofs/completeness/real-prover-link
    rpl = repo / "proofs/completeness/real-prover-link"
    for fp in sorted(rpl.glob("*.lean")):
        mod_to_file[fp.stem] = fp

    imports = {mod: parse_imports(fp) for mod, fp in sorted(mod_to_file.items())}
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(imports), encoding="utf-8")
    print(f"wrote {len(imports)} module import lists to {out_path}")

if __name__ == "__main__":
    main()
