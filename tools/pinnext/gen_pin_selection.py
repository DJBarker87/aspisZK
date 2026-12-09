#!/usr/bin/env python3
"""One effective selection table for the next pin.
usage: gen_pin_selection.py --tree <integration tree> --base <main's SELECTION-RELEASE-20261208.tsv> --commit <sha> --out <tsv>
Rows = every module of the base table (same path, sha256 re-read from the tree) plus the import closure of the
completeness link modules (SELECTION-COMPLETENESS-LINK.tsv), resolved through SELECTION-COMPLETENESS-DELTA.tsv and -LINK.tsv.
Reports: base files missing, hashes that changed against the base, imports that resolve nowhere."""
import argparse, csv, hashlib, pathlib, re, sys
ap = argparse.ArgumentParser()
for x in ("tree", "base", "commit", "out"): ap.add_argument("--" + x, required=True)
a = ap.parse_args(); T = pathlib.Path(a.tree); S = T / "build/proofs/selection"
LIB = {"Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli"}
IMP = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)
def imports(p):
    t = re.sub(r"/-.*?-/", "", p.read_text("utf-8", "replace"), flags=re.S); t = re.sub(r"--[^\n]*", "", t)
    return [i for i in IMP.findall(t) if i.split(".")[0] not in LIB]
rows = lambda f: list(csv.DictReader(open(f), delimiter="\t"))
base = {r["module"]: r for r in rows(a.base)}
comp = {}
for f in ("SELECTION-COMPLETENESS-DELTA.tsv", "SELECTION-COMPLETENESS-LINK.tsv"):
    for r in rows(S / f): comp[r["module"]] = r
e, missing, changed = {}, [], []
for m, r in base.items():
    p = T / r["tip_path"]
    if not p.is_file(): missing.append(m); continue
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    if h != r["sha256"]: changed.append(m)
    e[m] = dict(module=m, rule=r["rule"], source_path=r["tip_path"], commit=a.commit, sha256=h, **{"from": r["from"]}, tip_path=r["tip_path"])
todo = [r["module"] for r in rows(S / "SELECTION-COMPLETENESS-LINK.tsv")]; added, unres = [], set()
while todo:
    m = todo.pop()
    if m not in e:
        r = comp.get(m)
        if r is None: unres.add(m); continue
        p = T / r["tip_path"]
        if not p.is_file(): unres.add(m + " (file missing)"); continue
        e[m] = dict(module=m, rule=r.get("rule", "completeness"), source_path=r["tip_path"], commit=a.commit,
                    sha256=hashlib.sha256(p.read_bytes()).hexdigest(), **{"from": "completeness-quick"}, tip_path=r["tip_path"]); added.append(m)
        todo += imports(p)
    elif m in comp and e[m]["from"] == "completeness-quick": pass
for m in list(e):
    for i in imports(T / e[m]["tip_path"]):
        if i not in e: unres.add(f"{m} -> {i}")
with open(a.out, "w") as f:
    f.write("module\trule\tsource_path\tcommit\tsha256\tfrom\ttip_path\n")
    for m in sorted(e): r = e[m]; f.write("\t".join(r[k] for k in ("module", "rule", "source_path", "commit", "sha256", "from", "tip_path")) + "\n")
print(f"rows {len(e)}: base {len(base) - len(missing)} (missing {len(missing)}, sha changed {len(changed)}), completeness added {len(added)}; unresolved {len(unres)}")
for x in sorted(unres)[:15]: print("  UNRESOLVED", x)
for x in missing[:10]: print("  MISSING", x)
open(a.out + ".changed.txt", "w").write("\n".join(sorted(changed)) + "\n")
