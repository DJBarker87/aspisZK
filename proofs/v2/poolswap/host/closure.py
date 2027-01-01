import re, sys
from pathlib import Path
roots = [Path(r) for r in sys.argv[2:]]
EXT = ("Aeneas", "Mathlib", "Init", "Lean", "Std", "Batteries", "Qq", "Aesop", "Plausible", "ProofWidgets", "LeanSearchClient", "ImportGraph", "BCHLink", "ArkLib", "BCH")
def find(m):
    for r in roots:
        p = r / (m.replace(".", "/") + ".lean")
        if p.is_file(): return p
    return None
def imports(p):
    t = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
    return re.findall(r"^(?:public\s+)?import\s+([\w.]+)", t, flags=re.M)
seen = {}; stack = [sys.argv[1]]
while stack:
    m = stack.pop()
    if m in seen: continue
    if m.split(".")[0] in EXT: continue
    p = find(m)
    if p is None:
        print("MISSING", m); seen[m] = None; continue
    seen[m] = p
    stack += imports(p)
for m, p in sorted(seen.items(), key=lambda x: str(x[1])):
    print(m, p)
print(len(seen), "modules", file=sys.stderr)
