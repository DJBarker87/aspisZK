"""Collect per-file results and check the pre-witness security imports.

Run in the parent of build and vref. No object files are moved.
"""
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import os
import re
import runpy

if not __debug__:
    raise SystemExit("Assertions required")
here = Path(__file__).resolve().parent
root = Path.cwd()
os.chdir(root / "build")
runpy.run_path(str(here.parent / "compose4/audit.py"))["isolation"]()
os.chdir(root)
audit = []
for tree, filename in [("vref","verifier-runs.tsv"), ("build","runs.tsv")]:
    base = root / tree
    logs = base / "logs"
    names = sorted(str(p.relative_to(logs).with_suffix("")) for p in logs.rglob("*.time"))
    assert len(names) == (268 if tree == "vref" else 113)
    graph = {}
    for name in names:
        source = (base / "src" / (name+".lean")).read_text()
        imports = re.findall(r"^\s*(?:public\s+)?import\s+([\w.']+)", source, re.M)
        deps = [i.replace(".","/") for i in imports]
        graph[name] = [i for i in deps if i in names]
        if name == "compose5/Isolation" or not name.startswith("compose5/"):
            assert not any(i.startswith("compose5/") for i in deps)
    if tree == "vref":
        order = (base / "order").read_text().splitlines() + (root / "fixture_order").read_text().splitlines()
    else:
        order = [n for n in (base / "targets").read_text().splitlines() if n in names]
        order += [n for n in TopologicalSorter(graph).static_order() if n.startswith("compose5/")]
    assert sorted(order) == names
    rows = ["module\texit\twall_s\tmaxrss_kib\tswaps\tsource_sha256\taxiom_reports"]
    for i,name in enumerate(order):
        assert set(graph[name]) <= set(order[:i]), name
        line = (logs / (name+".time")).read_text().strip().split("\t")
        report = (logs / (name+".log")).read_text()
        assert len(line) == 6 and line[:2] == [name,"0"] and line[4] == "0", name
        digest = sha256((base / "src" / (name+".lean")).read_bytes()).hexdigest()
        assert line[5] == digest, name
        assert not re.search(r"sorryAx|uses .sorry.|error:|ofReduceBool|trustCompiler", report), name
        results = re.findall(r"^'[^'\n]+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)",report,re.M)
        rows.append("\t".join(line + [str(len(results))]))
        if name.startswith("compose5/") or name in ("iff/AcceptingFixture","compose4/Isolation","compose4/SoundProbe"):
            audit.extend(results)
    (root / filename).write_text("\n".join(rows)+"\n")
    for prefix in (["","compose5/"] if tree == "build" else [""]):
        rr = [l.split("\t") for l in rows[1:] if l.startswith(prefix)]
        print(tree,prefix,len(rr),round(sum(float(r[2]) for r in rr),2),max(int(r[3]) for r in rr))
for decl in ["jointWithdrawal","pageChecked","carrierBytes","acceptedCall","adapter_run","settled","packed","signedInvocation"]:
    found = [r for r in audit if r.startswith("'V2.Compose.Step3.Capture." + decl + "'")]
    assert len(found) == 1, decl
    print(decl, found[0].count(",")+1)
assert not any("LivenessRow" in r or "SplWitness" in r or "CpiWitness" in r for r in audit)
(root / "axioms.txt").write_text("\n".join(audit)+"\n")
print(len(audit),"axiom reports")
