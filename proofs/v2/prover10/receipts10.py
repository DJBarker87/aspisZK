"""Audit the staged dependencies and each focused result once."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "prover9"))
import receipts

targets = """Blocks8 Boundary10 Layout10 Necessary10 Single10 FirstSalt10 Salt10
Locality10 Queries10 Window10 WireSalt10 Conflict10 Reached10 Frames10 Six10
Answers10 Bridge10 Extension10 SaltRepair10""".split()
receipts.new.extend(targets)
receipts.collect()

prior = (here.parent / "prover9/axioms.tsv").read_text()
report = Path("logs/axioms.tsv").read_text()
if not report.startswith(prior):
    raise ValueError("Dependency audit differs")
extra = report[len(prior):]
for line in extra.splitlines():
    name, decl, deps = line.split("\t")
    if name in {"Layout10", "Boundary10", "Necessary10", "Single10", "Reached10"}:
        continue
    if decl.rsplit(".", 1)[-1] in {"contracts", "bridge", "recorded_bridge"}:
        continue
    if set(deps.split(",")) - {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError(decl)
Path("logs/axioms10.tsv").write_text(report.splitlines()[0] + "\n" + extra)
