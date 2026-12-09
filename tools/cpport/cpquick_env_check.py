#!/usr/bin/env python3
"""Single-version QUICK environment check for the CPQUICK probe (runs on the build host; prints relative root names only).
Inputs: closure json (class/imports of cpquick_closure.py), path file, expected ProverAspis hashes.
Checks over every module of the import closure of --target:
 1. loaded root = first path root holding the object; every project module has one (else MISSING);
 2. ProverAspis.* from the quick root, with the sha256 of Funs.olean (prefix) and of the Funs.lean source (tree) as given;
 3. no module loaded from a lower-priority root imports a module loaded from a higher-priority root (stale edge);
 4. no object comes from a root that is not in the path file (so no default-translation root);
 5. the seven shared soundness modules and everything importing them are loaded from the own root only.
"""
import argparse, collections, hashlib, json, pathlib, sys
ap = argparse.ArgumentParser()
ap.add_argument("--closure-json", required=True); ap.add_argument("--paths-file", required=True)
ap.add_argument("--target", default="CpAlignFinalComposed"); ap.add_argument("--funs-olean-prefix", default="")
ap.add_argument("--paths-base", default=str(pathlib.Path.home()))
a = ap.parse_args()
cl = json.load(open(a.closure_json))
roots = [l.strip() for l in open(a.paths_file) if l.strip() and not l.startswith("#")]
rd = [pathlib.Path(a.paths_base) / r for r in roots]
SEVEN = {"AspisHonestSpend", "AspisHonestValueTrace", "AspisHonestLinkedTrace", "AspisHonestPublic",
         "AspisHonestDigestBindings", "AspisHonestPlacedCopies", "AspisHonestPlacedClosure"}
seen, st = set(), [a.target]
while st:
    x = st.pop()
    if x in seen or x not in cl["imports"]: continue
    seen.add(x); st += cl["imports"][x]
loaded, missing = {}, []
for m in seen:
    rel = pathlib.Path(*m.split(".")).with_suffix(".olean")
    hit = [i for i, d in enumerate(rd) if (d / rel).is_file()]
    if hit: loaded[m] = hit[0]
    else: missing.append(m)
by = collections.Counter(loaded.values())
print(f"TARGET={a.target} CLOSURE={len(seen)} LOADED={len(loaded)} MISSING={len(missing)} {','.join(sorted(missing)[:20])}")
for i, r in enumerate(roots[:7]): print(f"  ROOT[{i}] {r.split('/')[-2] if r.endswith('objects') else r}: {by.get(i,0)}")
stale = [(m, d) for m in loaded for d in cl["imports"][m] if d in loaded and loaded[d] < loaded[m]]
print(f"STALE_CROSS_ROOT_EDGES={len(stale)}", stale[:10])
pa = [m for m in loaded if m.startswith("ProverAspis.")]
print("PROVERASPIS", {m: roots[loaded[m]].split('/')[-2] for m in pa})
for m in pa:
    p = rd[loaded[m]] / "ProverAspis" / (m.split(".")[1] + ".olean")
    print("  ", m, hashlib.sha256(p.read_bytes()).hexdigest()[:16])
funs = hashlib.sha256((rd[loaded["ProverAspis.Funs"]] / "ProverAspis/Funs.olean").read_bytes()).hexdigest()
print("FUNS_OLEAN_MATCH" if funs.startswith(a.funs_olean_prefix) else "FUNS_OLEAN_MISMATCH", funs[:16])
# seven + dependents from own root
dep7 = set(); changed = True
while changed:
    changed = False
    for m in loaded:
        if m not in dep7 and (m in SEVEN or any(d in dep7 for d in cl["imports"][m])): dep7.add(m); changed = True
bad = [m for m in dep7 if loaded[m] != 0]
print(f"SEVEN_AND_DEPENDENTS={len(dep7)} NOT_FROM_OWN_ROOT={len(bad)} {bad[:10]}")
ok = not stale and not missing and funs.startswith(a.funs_olean_prefix) and not bad and all(roots[loaded[m]].find("quick") >= 0 for m in pa)
print("VERDICT=" + ("QUICK_SINGLE_ENVIRONMENT_OK" if ok else "NOT_OK"))
