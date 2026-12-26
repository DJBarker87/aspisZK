"""Run from work/ after checking the thirteen targets."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "prover9"))
import receipts

receipts.old = """Blocks8 CopyHelperRefine5 ErrorSurface5 Checkpoints6 AttemptRefine5
Prover4Base Counter9 Bounds9 Receipt9 Recording9""".split()
receipts.new = ["Compression13", "Pilot13", "Connect13"]
receipts.collect()
rows = Path("logs/axioms.tsv").read_text().splitlines()
extra = [row for row in rows[1:] if row.split()[0] in receipts.new]
if len(extra) != 29:
    raise ValueError("expected 29 axiom reports")
for row in extra:
    if set(row.split("\t")[2].split(",")) - {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError(row)
Path("logs/axioms13.tsv").write_text("\n".join([rows[0], *extra]) + "\n")
