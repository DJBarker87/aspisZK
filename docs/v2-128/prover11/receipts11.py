"""Verify the focused closure, including each reported declaration and source hash."""
import re
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "prover9"))
import receipts

prior = (here.parent / "prover10/runs.tsv").read_text().splitlines()[1:]
order = [line.split()[0] for line in prior]
added = """Contracts11 Dedup11 Basic11 Sim11 Cells11 Bases11 Aux11 Any11 Free11 Count11""".split()
added += [f"Column11_{i}" for i in range(16)]
added += """Total11 Columns11 Ops11 Capacity11 Sparse11 Loops11 Tree11 Retained11 Path11
Schedule11 Ends11 Numbers11 Ids11 Mark11 Rows11""".split()
added += [f"Hash11_{i}" for i in range(6)]
added += "Reads11 Base11 Inactive11 Pad11 Helpers11 Prefix11 Copy11 Links11 Sums11 Algebra11 Pairs11".split()
added += [f"Pair11_{i}" for i in range(6)]
added += "Six11 Bridge11 Rounds11 Relation11 Withdrawal11".split()
seen = set()


def dependencies(name):
    if name in seen or name not in order + added:
        return
    seen.add(name)
    source = Path("src", name + ".lean").read_text()
    for dep in re.findall(r"^import (\S+)", source, re.M):
        dependencies(dep.replace(".", "/"))


dependencies("Withdrawal11")
if set(added) - seen:
    raise ValueError(sorted(set(added) - seen))
receipts.old = [name for name in order if name in seen]
receipts.new = added
receipts.collect()

runs = Path("logs/runs.tsv").read_text().splitlines()[1:]
known_hash = {line.split()[0]: line.split()[-1] for line in prior}
for row in runs:
    name, status, wall, peak, swaps, digest = row.split()
    if name in known_hash and digest != known_hash[name]:
        raise ValueError(name)

report = Path("logs/axioms.tsv").read_text().splitlines()
expected = []
for prev in ("prover9", "prover10"):
    for line in (here.parent / prev / "axioms.tsv").read_text().splitlines()[1:]:
        if line.split()[0] in receipts.old:
            expected.append(line)
if report[1:1+len(expected)] != expected:
    raise ValueError("dependency reports differ")
extra = report[1+len(expected):]
allowed = {"propext", "Quot.sound", "Classical.choice"}
for line in expected:
    allowed.update(line.split("\t")[2].split(","))
for line in extra:
    name, decl, axes = line.split("\t")
    if name not in added or set(axes.split(",")) - allowed:
        raise ValueError(line)
Path("logs/axioms11.tsv").write_text("\n".join([report[0], *extra]) + "\n")
print(len(runs), "targets,", len(expected), "prior reports,", len(extra), "new reports")
