#!/usr/bin/env python3
"""Regenerate MANIFEST-ADD-V3.tsv from the sources at the branch tip (run from the worktree root).
Usage: manifest8.py DIR [--check]  where DIR holds copies of the build host's fund-v3 modpaths.json, x23.json and
unified-20261126 plan.json (as uplan.json). Roots: the imports of lean/FundAxiomsV10.lean (the six fund
headlines, the satisfiers and the carrier/tag/fee theorems), plus the retained genesis/rollover
System-page Tx roots repaired for landing F2. A module of the import closure gets a row unless
its source sha256 equals its entry in x23 or in the unified plan (already published). Every row's sha256 is
the sha256 of the file at source_path. The import regex is plan3.py's."""
import json,re,hashlib,os,sys
S=sys.argv[1]; root="evidence/fund-v3-20261201/lean/FundAxiomsV10.lean"; out="evidence/fund-v3-20261201/MANIFEST-ADD-V3.tsv"
mp=json.load(open(S+"/modpaths.json"))
X={r['module']:r['sha256'] for r in json.load(open(S+"/x23.json"))['modules']}
U={k:v['sha256'] for k,v in json.load(open(S+"/uplan.json"))['modules'].items()}
IMP=re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",re.M)
old={l.split("\t")[0]:l.rstrip("\n").split("\t") for l in open(out) if not l.startswith("module\t")}
def path(m):
    rel=m.replace(".","/")+".lean"
    cands=([old[m][2]] if m in old else [])+([mp[m]] if m in mp else [])+[
        "docs/research/future-version/lean/refine/"+rel,"evidence/fund-v3-20261201/lean/"+rel]
    return next((c for c in cands if os.path.exists(c)),None)
seen={};order=[]
def dfs(m):
    if m in seen: return
    p=path(m); seen[m]=p
    if p is None: return   # no source in the tree: published elsewhere or a docstring match
    for i in IMP.findall(open(p).read()): dfs(i)
    order.append(m)
sys.setrecursionlimit(100000)
for i in IMP.findall(open(root).read()): dfs(i)
for i in ("AspisTxGenesisSystem42", "AspisTxRolloverSystem42"): dfs(i)
order.append("FundAxiomsV10"); seen["FundAxiomsV10"]=root
rows=[]
for m in order:
    p=seen[m]; b=open(p,"rb").read(); h=hashlib.sha256(b).hexdigest()
    if X.get(m)==h or U.get(m)==h: continue
    rows.append((m,old[m][1] if m in old else "fund lane v3 repair/new",p,h," ".join(IMP.findall(b.decode()))))
rendered = "module\torigin\tsource_path\tsha256\timports\n" + "".join("\t".join(r)+"\n" for r in rows)
if "--check" in sys.argv[2:]:
    assert open(out).read() == rendered, "manifest differs from source closure"
else:
    with open(out,"w") as f: f.write(rendered)
print(len(order),"modules in closure;",len(rows),"rows")
