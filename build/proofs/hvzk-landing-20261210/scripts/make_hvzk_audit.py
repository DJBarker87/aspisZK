#!/usr/bin/env python3
"""Generate the HVZK landing audit (10 December 2026) from the landing tree: pin-next audit generator, selection
SELECTION-HVZK-20261210.tsv, plus the seven HVZK step 3 audit sources (build/proofs/hvzk3-20261210/audit-src).
The end-to-end and sequence-invariant modules carry their own `#print axioms` lines; those print in the replay log of each module.

usage: make_release_audit.py <landing tree> <out dir>

For every audit source of the 3 December frozen-pin audit (build/proofs/frozen-pin/audits/src/*.lean): keep the
file when every module it imports is in the release selection (SELECTION-HVZK-20261210.tsv), otherwise list it
as retired with the missing modules. Add one file for the headline rows (HEADLINES.tsv and
HEADLINES-REDIRECT-PAGE.tsv). Each generated file is `import ...`, `set_option pp.fullNames true`, then
`#check @T` and `#print axioms T` per theorem, exactly as the 3 December files do.
Writes <out>/src/*.lean and <out>/AUDIT-PLAN.tsv (file, status, theorems, missing imports).
"""
import csv, pathlib, re, sys

T, O = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
sel = {r["module"] for r in csv.DictReader(open(T / "build/proofs/selection/SELECTION-HVZK-20261210.tsv"), delimiter="\t")}
IMP = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)", re.M)
AX = re.compile(r"^#print axioms\s+(\S+)", re.M)
(O / "src").mkdir(parents=True, exist_ok=True)
plan = []
for f in sorted((T / "build/proofs/frozen-pin/audits/src").rglob("*.lean")):
    t = f.read_text()
    imps = IMP.findall(t); ths = AX.findall(t)
    miss = [i for i in imps if i.split(".")[0] not in ("Mathlib", "Aeneas", "Lean", "Std", "Init") and i not in sel]
    if miss:
        # keep the file without the retired imports; a theorem that then does not exist is reported by Lean as an
        # unknown constant and counted as retired with its module
        t = "\n".join(l for l in t.split("\n") if not (IMP.match(l) and IMP.match(l).group(1) in miss)) 
        (O / "src" / f.name).write_text(t)
        plan.append((f.stem, "reduced", len(ths), ",".join(miss)))
        continue
    (O / "src" / f.name).write_text(t)
    plan.append((f.stem, "kept", len(ths), ""))
for f in sorted((T / "build/proofs/hvzk3-20261210/audit-src").glob("*.lean")):
    t = f.read_text(); imps = IMP.findall(t)
    miss = [i for i in imps if i.split(".")[0] not in ("Mathlib", "Aeneas", "Lean", "Std", "Init") and i not in sel]
    if miss: sys.exit(f"ERROR: {f.name} imports outside the selection: {miss}")
    (O / "src" / f.name).write_text(t); plan.append((f.stem, "kept", len(AX.findall(t)), ""))
rows = []
for h in ("HEADLINES.tsv", "HEADLINES-REDIRECT-PAGE.tsv"):
    rows += list(csv.DictReader(open(T / "build/proofs/selection" / h), delimiter="\t"))
miss = sorted({r["module"] for r in rows if r["module"] not in sel})
if miss:
    sys.exit(f"ERROR: headline modules outside the release selection: {miss}")
# one file per headline module: the privacy page chain (WireMultiStartPrivacy) and the redirect page chain
# (MultiStartPrivacy) declare the same constant ManySpend.MultiStartPrivacy.privacy_starts, so they cannot be
# imported into one Lean environment
for m in sorted({r["module"] for r in rows}):
    body = ["import " + m, "set_option pp.fullNames true"]
    th = [r["theorem"] for r in rows if r["module"] == m]
    for x in th:
        body += [f"#check @{x}", f"#print axioms {x}"]
    (O / "src" / f"ReleaseHeadline_{m}.lean").write_text("\n".join(body) + "\n")
    plan.append((f"ReleaseHeadline_{m}", "new", len(th), ""))
with open(O / "AUDIT-PLAN.tsv", "w") as w:
    w.write("file\tstatus\ttheorems\tmissing_imports\n")
    for p in plan:
        w.write("\t".join(map(str, p)) + "\n")
for p in plan:
    print(*p, sep="\t")
