"""Save every #print axioms result, including external contracts."""
from pathlib import Path
import re

src = Path("src/AspisV2Client/Smoke.lean").read_text()
log = Path("Smoke.log").read_text()
expected = re.findall(r"^#print axioms (\S+)", src, re.M)
reports = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
if [n for n, _ in reports] != expected or len(expected) != 49:
    raise ValueError("missing or unexpected axiom report")
rows = ["theorem\taxioms"]
for name, text in reports:
    axioms = sorted(item.strip() for item in text.split(",") if item.strip())
    rows.append(name + "\t" + ", ".join(axioms))
Path("axioms.tsv").write_text("\n".join(rows) + "\n")
