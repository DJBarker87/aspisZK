#!/usr/bin/env python3
"""Stage the bookkeeping recompile: AspisX1.Funs (re-emitted, fresh Pool id) and every module that imports it transitively,
on top of the landing replay (hvland-1fe32599635). src and objects are hard-linked copies of the landing's; the rebuild set's
objects are removed first; plan.json keeps only the rebuild set, with deps restricted to it (other deps are compiled)."""
import collections, hashlib, json, os, pathlib, shutil, subprocess, sys
O = pathlib.Path.home() / "project-offloads"; L = O / "hvland-1fe32599635/stage"; W = O / "devhvzk-20261210"; B = W / "recompile"
NEW = W / "emit/packages/verifier/src/AspisX1/Funs.lean"
assert not B.exists(), "recompile dir exists"
plan = json.load(open(L / "plan.json")); mods = plan["modules"]
rev = collections.defaultdict(set)
for m, i in mods.items():
    for d in i["deps"]: rev[d].add(m)
seed = "AspisX1.Funs"; assert seed in mods
S = {seed}; q = [seed]
while q:
    for y in rev[q.pop()]:
        if y not in S: S.add(y); q.append(y)
B.mkdir()
subprocess.run(["cp", "-al", str(L / "src"), str(B / "src")], check=True)
subprocess.run(["cp", "-al", str(L / "objects"), str(B / "objects")], check=True)
f = B / "src/AspisX1/Funs.lean"; f.unlink(); shutil.copyfile(NEW, f)
removed = 0
for m in S:
    for ext in (".olean", ".ilean"):
        p = B / "objects" / (m.replace(".", "/") + ext)
        if p.exists(): p.unlink(); removed += 1
new = {m: dict(mods[m], deps=[d for d in mods[m]["deps"] if d in S]) for m in S}
new[seed]["sha256"] = hashlib.sha256(f.read_bytes()).hexdigest()
out = dict(plan, modules=new, module_count=len(new), note="devnet-hvzk bookkeeping recompile: AspisX1.Funs and its importers on the landing objects")
(B / "plan.json").write_text(json.dumps(out))
print(f"rebuild set {len(S)} modules; object files removed {removed}; AspisX1.Funs sha256 {new[seed]['sha256']}")
