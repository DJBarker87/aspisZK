#!/usr/bin/env python3
"""Build SELECTION-HVZK-20261210.tsv from the HVZK pin selection (SELECTION-PIN-NEXT.tsv as updated on
codex/hvzk-pin-20261209) plus the end-to-end and sequence-invariant modules of the landing branch.

usage: make_selection_hvzk.py <tree> <commit-label>

Rules: (1) every existing row keeps its module, rule, from and tip_path; its sha256 is recomputed from the tree and any
change is reported; (2) every .lean file under proofs/end-to-end and proofs/sequence-invariants that is not yet a row
becomes a row (rule `shared`, from `hvzk-landing-e2e`); (3) a module name collision with a different path is an error unless the bytes are equal (the sequence-invariants copy is kept).
Output: build/proofs/selection/SELECTION-HVZK-20261210.tsv and a change list on stdout."""
import csv, hashlib, pathlib, sys
T = pathlib.Path(sys.argv[1]); label = sys.argv[2]
S = T / "build/proofs/selection"
rows = list(csv.DictReader(open(S / "SELECTION-PIN-NEXT.tsv"), delimiter="\t"))
by = {r["module"]: r for r in rows}
changed = []
for r in rows:
    p = T / r["tip_path"]
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    if h != r["sha256"]:
        changed.append((r["module"], r["sha256"][:12], h[:12])); r["sha256"] = h; r["commit"] = label
added = []
# Excluded on purpose (see LANDING-RECORD): imports contracts.CoreOptionResultCombinators_poolIsOkAnd, a contract row retired from
# the selection by the pin of 9 December 2026; supplementary module with no dependents. E2EPoolCostT2: unimported scratch file of the
# f17 line, redeclares three theorems of E2EPoolCostProofs (compile error), not in the M-F1-7 receipts.
EXCLUDE = {"PoolMultiMasterFrame9", "E2EPoolCostT2"}
for d in ("proofs/sequence-invariants", "proofs/end-to-end"):
    for p in sorted((T / d).glob("*.lean")):
        m = p.stem; rel = str(p.relative_to(T))
        if m in EXCLUDE:
            print(f"EXCLUDED {m}"); continue
        if m in by:
            if by[m]["tip_path"] != rel:
                if by[m]["sha256"] == hashlib.sha256(p.read_bytes()).hexdigest():
                    print(f"DUPLICATE-SAME-BYTES {m}: keep {by[m]['tip_path']}, ignore {rel}"); continue
                sys.exit(f"collision {m}: {by[m]['tip_path']} vs {rel}")
            continue
        r = dict(module=m, rule="shared", source_path=rel, commit=label, sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
                 **{"from": "hvzk-landing-e2e"}, tip_path=rel)
        rows.append(r); by[m] = r; added.append(m)
rows.sort(key=lambda r: r["module"])
cols = ["module", "rule", "source_path", "commit", "sha256", "from", "tip_path"]
with open(S / "SELECTION-HVZK-20261210.tsv", "w") as f:
    f.write("\t".join(cols) + "\n")
    for r in rows: f.write("\t".join(r[c] for c in cols) + "\n")
print(f"rows {len(rows)}; sha256 recomputed for {len(changed)}; added {len(added)}")
for c in changed: print("CHANGED", *c)
for a in added: print("ADDED", a)
