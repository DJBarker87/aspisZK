"""Audit the focused PIN-5 closure and preserve successful Lean receipts."""
from pathlib import Path
import hashlib
import os
import re

base = Path(os.environ["PIN5_BASE"])
seen = set()
local = []

def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def visit(name):
    if name in seen:
        return
    seen.add(name)
    path = Path("src", name + ".lean")
    if not path.is_file():
        assert name.split("/")[0] in {"BCHLink", "Lean", "Lake", "Std", "Aeneas", "Mathlib", "Batteries", "Init", "Qq", "Aesop"}, name
        return
    for dep in re.findall(r"^(?:public )?import ([\w.]+)", path.read_text(), re.M):
        visit(dep.replace(".", "/"))
    obj = Path("lib", name + ".olean")
    if not obj.is_file():
        assert (base / obj).is_file() and sha(base / path) == sha(path), name
        return
    assert not obj.is_symlink()
    local.append(name)

visit("ComposeCoupled")
# The focused PROVER5 sequence also includes this independent arithmetic check.
visit("HonestSum6")
assert set(local) == {p.stem for p in Path("lib").glob("*.olean")}

runs = ["module\texit\twall_s\trss_kib\tswaps\tsource_sha256"]
reports = []
for name in local:
    row = Path("logs", name + ".time").read_text().strip()
    module, status, _, _, swaps, digest = row.split("\t")
    assert (module, status, swaps, digest) == (name, "0", "0", sha(Path("src", name + ".lean")))
    runs.append(row)
    log = Path("logs", name + ".log").read_text()
    assert not re.search(r"sorryAx|uses .sorry.|: error|ofReduceBool|trustCompiler", log)
    for decl, deps in re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]",log,re.M):
        deps = " ".join(deps.split())
        reports.append(f"{name}\t{decl}\t{deps}")

for target in ("V2.Coupling.largerDistance", "V2.Coupling.coordinate", "V2.Coupling.allColumns", "V2.Coupling.sequence",
               "V2.Coupling.pinnedDriver", "V2.Coupling.pinnedMatch", "V2.Coupling.classify",
               "V2.ComposeCoupled.loggedPrivacy", "V2.ComposeCoupled.marginal",
               "V2.Coupling.untilFailureFor", "V2.Coupling.untilFailure", "V2.ComposeCoupled.privacy", "V2.Coupling.distance",
               "OpenHash.V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid"):
    assert any(row.split("\t")[1] == target for row in reports), target
Path("runs.tsv").write_text("\n".join(runs) + "\n")
Path("axioms.tsv").write_text("module\tdeclaration\tdependencies\n" + "\n".join(reports) + "\n")
print(len(local), "focused jobs,", len(reports), "axiom reports")
