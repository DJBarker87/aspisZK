#!/usr/bin/env python3
"""Check the `#print axioms` output of the keysproof modules: no sorryAx, no reduceBool/trustCompiler, and
every axiom of every printed declaration lies in the three logical axioms or the UNIFY10 axiom union.
Usage: audit_keys.py LOGDIR OUT_TSV UNIFY10_AXIOMS_TSV"""
import re, sys
from pathlib import Path
logdir, out, unify = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in open(unify):
    _, _, axs = line.rstrip("\n").partition("\t")
    allowed |= {a.strip() for a in axs.split(",") if a.strip()}
rows, bad = [], []
for lg in sorted(logdir.rglob("*.log")):
    for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]", lg.read_text(errors="ignore"), re.S):
        ax = sorted(a.strip() for a in m.group(2).replace("\n", " ").split(","))
        if {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} & set(ax) or not set(ax) <= allowed:
            bad.append(m.group(1))
        rows.append((m.group(1), ax))
if len(rows) < 6:
    bad.append(f"expected at least 6 audited declarations, found {len(rows)}")
with open(out, "w") as f:
    for n, ax in rows:
        f.write(n + "\t" + ", ".join(ax) + "\n")
print("keys audit:", len(rows), "declarations" if not bad else "FAILED " + ", ".join(bad))
sys.exit(1 if bad else 0)
