"""Extract only the axiom lists requested by the new source files."""
from pathlib import Path
import re

print("declaration\taxioms")
for name in ("Noise7", "Withdrawal7", "Evaluation7", "Contracts7", "Retry7", "Host7",
             "Recovered7", "Checkpoint7", "Seeds7", "Iterator7", "End7", "Wire7"):
    src = Path("src", name + ".lean").read_text()
    log = Path("logs", name + ".log").read_text()
    expected = re.findall(r"^#print axioms (\S+)", src, re.M)
    results = re.findall(r"'(V2\.Prover7\.[^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    if not expected or expected != [n.split(".")[-1] for n, _ in results]:
        raise ValueError(f"missing axiom audit in {name}")
    for decl, axioms in results:
        deps = sorted(a.strip() for a in axioms.split(","))
        if {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}.intersection(deps):
            raise ValueError(decl)
        print(decl, ",".join(deps), sep="\t")
