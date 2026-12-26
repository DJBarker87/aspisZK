"""Check the build order, source hashes, resource receipts and printed axioms."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "prover9"))
import receipts

prior = (here.parent / "prover11/runs.tsv").read_text().splitlines()[1:]
prior += [line for line in (here.parent / "prover8/runs.tsv").read_text().splitlines()
          if line.split()[0] in ("Record8", "Inputs8")]
known = {line.split()[0]: line.split()[-1] for line in prior}
added = "Transition12 Pose12 Reflect12 Payment12".split()
added += [f"Block12_{i}" for i in range(0, 57, 3)]
added += ["Blocks12"] + [f"Slots12_{i}" for i in range(0, 24, 6)] + ["Lanes12"]
added += "Num12 Raw12 Dual12 Inputs12 Args12 Circle12".split()
added += [f"Entries12_{i}" for i in range(0, 64, 8)]
added += "Weights12 Nodes12 Recorded12 Execution12 Outcomes12 Opening12".split()
added += [f"Seed12_{key}" for key in ("sourceSeed", "treeSeed", "tree1", "tree2", "tree3")]
added += "Seeds12 Domain12 Hint12 Step12 Geometry12 Projection12 Cubic12 Padded12 Withdrawal12".split()
receipts.old = list(known)
receipts.new = added
receipts.collect()

runs = Path("logs/runs.tsv").read_text().splitlines()[1:]
for row in runs:
    name, _, _, _, _, digest = row.split()
    if name in known and digest != known[name]:
        raise ValueError(name)

reports = Path("logs/axioms.tsv").read_text().splitlines()
expected = []
for prev in ("prover9", "prover10", "prover11", "prover8"):
    for line in (here.parent / prev / "axioms.tsv").read_text().splitlines()[1:]:
        name = line.split()[0]
        if name in known and ((prev == "prover8") == (name in ("Record8", "Inputs8"))):
            expected.append(line)
if reports[1:1+len(expected)] != expected:
    raise ValueError("dependency reports differ")
extra = reports[1+len(expected):]
standard = {"propext", "Quot.sound", "Classical.choice"}
pinned = next(set(line.split("\t")[2].split(",")) for line in expected
              if line.split()[1] == "V2.Prover11.real_withdrawal")
# Lean shortens these names under `open alloc.vec` in Withdrawal11.
pinned |= {"alloc.vec." + a for a in pinned if a.startswith("Vec.")}
for line in extra:
    name, decl, axes = line.split("\t")
    allow = pinned if name in {"Execution12", "Outcomes12", "Opening12", "Padded12", "Withdrawal12"} else standard
    if name not in added or set(axes.split(",")) - allow:
        raise ValueError(line)
Path("logs/axioms12.tsv").write_text("\n".join([reports[0], *extra]) + "\n")
print(len(runs), "targets,", len(expected), "prior reports,", len(extra), "new reports")
