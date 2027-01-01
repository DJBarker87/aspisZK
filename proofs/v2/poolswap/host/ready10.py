import sys
from pathlib import Path
B = Path(sys.argv[1])
s10 = {}
for l in open(B / "selection10.tsv"):
    pkg, mod, sha, root = l.rstrip("\n").split("\t"); s10.setdefault(mod, []).append((sha, root))
miss = 0
for l in open(sys.argv[2]):
    m, pkg, sha = l.rstrip("\n").split("\t")
    if m.startswith("AspisV2Pool.") or m in ("funds11.EmptyRoots24", "funds11.Poseidon24Ref"): continue
    root = [r for s, r in s10[m] if s == sha][0]
    if not (B / root / "lib" / (m.replace(".", "/") + ".olean")).is_file(): miss += 1
print(miss)
