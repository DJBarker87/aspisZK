#!/usr/bin/env python3
"""Check the `#print axioms` log of AuditComplete11: no sorryAx, no reduceBool/trustCompiler, and the
axiom set of every headline contained in the UNIFY10 set of `fresh_driver_noPublication_bound` plus
the three logical axioms.  Usage: audit_complete11.py LOG UNIFY10_AXIOMS_TSV OUT_TSV"""
import re, sys
log, unify, out = sys.argv[1:4]
text = open(log).read()
base, allax = None, set()
for line in open(unify):
    n, _, axs = line.rstrip("\n").partition("\t")
    s = {a.strip() for a in axs.split(",")}
    allax |= s
    if n.endswith("fresh_driver_noPublication_bound"):
        base = s
assert base, "no UNIFY10 reference row"
logical = {"propext", "Classical.choice", "Quot.sound"}
rows, bad = [], []
for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]", text, re.S):
    ax = sorted(a.strip() for a in m.group(2).replace("\n", " ").split(","))
    # the real-wallet headline may use any axiom of the UNIFY10 cone; the completeness headlines only the fresh-driver set
    allowed = (allax if "RealWallet10" in m.group(1) else base) | logical
    if {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} & set(ax) or not set(ax) <= allowed:
        bad.append(m.group(1))
    rows.append((m.group(1), ax))
if len(rows) != 20:
    bad.append(f"expected 20 headlines, found {len(rows)}")
with open(out, "w") as f:
    for n, ax in rows:
        f.write(n + "\t" + ", ".join(ax) + "\n")
print("audit ok:", len(rows), "declarations" if not bad else "FAILED " + ", ".join(bad))
sys.exit(1 if bad else 0)
