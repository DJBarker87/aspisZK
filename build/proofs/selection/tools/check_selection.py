#!/usr/bin/env python3
"""Check SELECTION.tsv inside a work tree of the branch: one row per module, no conflict row, every source present at
commit:source_path and at the index entry of tip_path with the stated sha256, and the selection closed under imports.
Prints the modules that import AspisX2.* (the Pool emission) with their selection origin.
usage: check_selection.py [SELECTION.tsv]   (run in the branch's work tree; revisions must be fetchable)"""
import sys, subprocess, csv, hashlib, re, collections
f = sys.argv[1] if len(sys.argv) > 1 else "build/proofs/selection/SELECTION.tsv"
rows = list(csv.DictReader(open(f), delimiter="\t"))
src = [r for r in rows if r["rule"] != "library"]
bad = []
c = collections.Counter(r["module"] for r in rows)
bad += [("ambiguous", m) for m, k in c.items() if k > 1]
bad += [("rule", r["module"], r["rule"]) for r in rows if r["rule"] in ("conflict", "no-source")]
def batch(specs):
    out = subprocess.run(["git", "cat-file", "--batch"], input="".join(s + "\n" for s in specs).encode(), capture_output=True, check=True).stdout
    res, i = [], 0
    while i < len(out):
        j = out.index(b"\n", i); h = out[i:j].split()
        if h[-1] == b"missing": res.append(None); i = j + 1; continue
        n = int(h[2]); res.append(out[j+1:j+1+n]); i = j + 2 + n
    return res
at_rev = batch([f"{r['commit']}:{r['source_path']}" for r in src])
at_tip = batch([f":{r['tip_path']}" for r in src])
imp = re.compile(rb"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)
def uncomment(b):
    # Preserve line boundaries while removing nested Lean block and line comments.
    out = bytearray(); i = 0; depth = 0
    while i < len(b):
        pair = b[i:i+2]
        if pair == b"/-": depth += 1; out.extend(b"  "); i += 2
        elif depth and pair == b"-/": depth -= 1; out.extend(b"  "); i += 2
        elif not depth and pair == b"--":
            j = b.find(b"\n", i); j = len(b) if j < 0 else j
            out.extend(b" " * (j-i)); i = j
        else:
            out.append(b[i] if not depth or b[i] == 10 else 32); i += 1
    return bytes(out)

LIB = {"Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli"}
mods = {r["module"] for r in src}
unres = []; pool_importers = []
for r, a, t in zip(src, at_rev, at_tip):
    if a is None or hashlib.sha256(a).hexdigest() != r["sha256"]: bad.append(("source-at-revision", r["module"], r["commit"]))
    if t is None or hashlib.sha256(t).hexdigest() != r["sha256"]: bad.append(("tip-path", r["module"], r["tip_path"]))
    if t:
        ds = {d.decode() for d in imp.findall(uncomment(t))}
        for d in ds:
            if d not in mods and d.split(".")[0] not in LIB: unres.append((r["module"], d))
        if any(d.startswith("AspisX2") for d in ds): pool_importers.append((r["module"], r["from"], r["rule"], sorted(d for d in ds if d.startswith("AspisX2"))))
print("rows", len(rows), "| sources", len(src), "| problems", len(bad), "| unresolved imports", len(unres))
for b in bad[:30]: print("BAD", b)
for u in unres[:30]: print("UNRESOLVED", u)
print("importers of AspisX2.*:", len(pool_importers))
for p in sorted(pool_importers): print("POOL", *p)
sys.exit(1 if bad or unres else 0)
