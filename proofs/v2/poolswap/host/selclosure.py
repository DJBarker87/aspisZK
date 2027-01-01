import os
# Closure of ROOT over the PIN-9 replay selection (module -> package from SELECTION-PIN9.tsv).
# Sources are read from MAIN/<package>/src (staged PIN-6 main root); overlay modules are reported.
import hashlib, re, sys
from pathlib import Path
sel_path, main, root = sys.argv[1], Path(sys.argv[2]), sys.argv[3]
pfxs = sys.argv[4:]
EXT = ("Aeneas", "Mathlib", "Init", "Lean", "Std", "Batteries", "Qq", "Aesop", "Plausible", "ProofWidgets", "LeanSearchClient", "ImportGraph", "BCHLink", "ArkLib", "BCH")
rows = {}
for line in open(sel_path).read().splitlines()[1:]:
    o, pkg, mod, rule, src, sha, dc = line.split("\t")
    rows.setdefault(mod, []).append((pkg, rule, src, sha))
def pick(mod, base):
    c = rows[mod]
    if base:
        for r in c:
            if r[0] == "pin5_base": return r
    for r in c:
        if r[0] != "pin5_base": return r
    return c[0]
def imports(text):
    t = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return [i for i in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", t, flags=re.M) if i.split(".")[0] not in EXT]
nodes = {}; stack = [(False, root)]
while stack:
    base, m = stack.pop()
    key = (base, m)
    if key in nodes: continue
    r = pick(m, base)
    pkg = r[0]
    p = main / pkg / "src" / (m.replace(".", "/") + ".lean")
    if not p.is_file() and os.environ.get("REPO") and ":" not in r[2]:
        p = Path(os.environ["REPO"]) / r[2]
    ok = p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest() == r[3]
    nodes[key] = (pkg, r[1], r[3], p if p.is_file() else None, ok)
    text = p.read_text() if p.is_file() else ""
    for i in imports(text):
        # replay rule: same base flag first, else base
        if (base and any(x[0] == "pin5_base" for x in rows.get(i, []))) or (not base and any(x[0] != "pin5_base" for x in rows.get(i, []))):
            stack.append((base, i))
        else:
            stack.append((True, i))
deps = {}
for (base, m), v in nodes.items():
    t = v[3].read_text() if v[3] else ""
    deps[(base, m)] = [k for k in nodes if k[1] in imports(t) and (k[0] == base or k[0])]
memo = {}
def hit(k, pf):
    if (k, pf) in memo: return memo[(k, pf)]
    memo[(k, pf)] = False
    r = k[1].startswith(pf) or any(hit(d, pf) for d in deps[k])
    memo[(k, pf)] = r; return r
print(len(nodes), "modules;", sum(1 for v in nodes.values() if v[4]), "source digests match the PIN-9 selection")
for k, v in sorted(nodes.items(), key=lambda x: x[0][1]):
    if not v[4]: print("  digest differs/missing:", k[1], v[0], v[1])
for pf in pfxs:
    hs = sorted(k[1] for k in nodes if hit(k, pf))
    print(len(hs), "depend on", pf)
    if len(hs) < 60: print("   ", " ".join(hs))
import os
if os.environ.get("LIST"):
    with open(os.environ["LIST"], "w") as fh:
        for (base, m), v in sorted(nodes.items(), key=lambda x: x[0][1]):
            fh.write(f"{m}\t{v[0]}\t{v[2]}\n")
