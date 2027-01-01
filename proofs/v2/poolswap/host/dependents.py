# which modules in the closure of ROOT depend (transitively) on any module with prefix PFX
import re, sys
from pathlib import Path
root, pfx = sys.argv[1], sys.argv[2]
roots = [Path(r) for r in sys.argv[3:]]
EXT = ("Aeneas", "Mathlib", "Init", "Lean", "Std", "Batteries", "Qq", "Aesop", "Plausible", "ProofWidgets", "LeanSearchClient", "ImportGraph", "BCHLink", "ArkLib", "BCH")
def find(m):
    for r in roots:
        p = r / (m.replace(".", "/") + ".lean")
        if p.is_file(): return p
def imports(p):
    t = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
    return [i for i in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", t, flags=re.M) if i.split(".")[0] not in EXT]
deps = {}; stack = [root]
while stack:
    m = stack.pop()
    if m in deps: continue
    p = find(m); deps[m] = imports(p) if p else []
    stack += deps[m]
memo = {}
def hits(m):
    if m in memo: return memo[m]
    memo[m] = False
    r = m.startswith(pfx) or any(hits(d) for d in deps[m])
    memo[m] = r; return r
bad = sorted(m for m in deps if hits(m))
print(len(deps), "in closure;", len(bad), "depend on", pfx)
for m in bad: print(" ", m, find(m))
