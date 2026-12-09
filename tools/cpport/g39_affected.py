#!/usr/bin/env python3
"""Compute S: modules (port root + real-prover-link sources) whose import closure contains a G39-changed module."""
import pathlib, subprocess, sys, re, csv
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from wave_build import parse_imports
repo = pathlib.Path(__file__).resolve().parents[2]
changed = [pathlib.Path(l).stem for l in subprocess.check_output(
    ["git","diff","--name-only","eda951367f2","5f2fb7623ae","--","proofs/completeness"],cwd=repo,text=True).split()]
cs = set(changed)
files = {}
for p in subprocess.check_output(["git","ls-files","*.lean"],cwd=repo,text=True).split():
    files.setdefault(pathlib.Path(p).stem, []).append(p)
roots = [l.strip() for l in open(sys.argv[1]) if l.strip()]
roots += [p.stem for p in (repo/"proofs/completeness/real-prover-link").glob("*.lean")]
deps = {}
def imps(m):
    if m in deps: return deps[m]
    deps[m] = []
    if m in files:
        # prefer path in real-prover-link, else first
        c = sorted(files[m], key=lambda x: ("real-prover-link" not in x, x))[0]
        deps[m] = parse_imports(repo/c)
        for d in deps[m]: imps(d)
    return deps[m]
for r in set(roots): imps(r)
memo = {}
def reach(m):  # returns (changed module reached, direct?) or None
    if m in memo: return memo[m]
    memo[m] = None
    best = None
    for d in deps.get(m, []):
        if d in cs: best = (d, "direct"); break
    if not best:
        for d in deps.get(m, []):
            r = reach(d)
            if r: best = (r[0], "transitive via " + d); break
    memo[m] = best
    return best
rows = []
for m in sorted(set(roots)):
    if m in cs: continue
    r = reach(m)
    if r:
        loc = "port" if m in {p.stem for p in (repo/"proofs/completeness/real-prover-link").glob("*.lean")} else "upstream-recompiled"
        rows.append((m, loc, r[0], r[1]))
w = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
w.writerow(["module","class","changed_module_reached","direct_or_transitive"])
for r in rows: w.writerow(r)
