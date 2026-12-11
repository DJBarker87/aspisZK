"""Compute adjacent differences in the two instruction 14 traces."""
from pathlib import Path
import re
import sys

labels = {
    "parsed": "Statement and proof format",
    "semantic": "Expansion and spend checks",
    "prepare": "Opening transcript and powers",
    "query-part:0:0": "Query geometry and coefficients",
    "query-part:0:1": "First fold, base columns",
    "query-part:0:2": "First fold, extension columns",
    "query-part:0:3": "Second fold",
    "query-part:5:0": "Fold equality and relation",
    "final": "Final sumcheck and evaluations",
    "merkle:0": "Merkle authentication",
}
data = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("measurements.txt")
lines = data.read_text().splitlines()
records = {}
for mode in ("baseline", "observed"):
    for kind in ("transfer", "withdrawal"):
        head = lines.pop(0).split()
        if head[:2] != [mode, kind]:
            sys.exit(f"Missing {mode} {kind}")
        total = int(head[2])
        marks = {}
        while lines:
            line = lines.pop(0)
            if line.endswith(" success"):
                break
            if line.startswith("Program log: r1:") and not line.endswith("heap-high-water"):
                key = line.split("r1:")[1]
                match = re.fullmatch(r"Program consumption: (\d+) units remaining", lines.pop(0))
                if not match or key in marks:
                    sys.exit(f"Invalid counter at {key}")
                marks[key] = int(match[1])
        else:
            sys.exit("Missing success")
        values = {}
        if mode == "observed":
            last = marks["begin"]
            for key, label in labels.items():
                now = marks[key]
                if now >= last:
                    sys.exit(f"Invalid order at {key}")
                values[label] = last - now
                last = now
            values["Entry and exit"] = total - sum(values.values())
        values[mode] = total
        records.setdefault(kind, {}).update(values)
if lines:
    sys.exit("Unexpected records")
for row in [*labels.values(), "Entry and exit", "observed", "baseline"]:
    print(f"{row:34} {records['transfer'][row]:10,} {records['withdrawal'][row]:10,}")

if len(sys.argv) == 1 or len(sys.argv) == 3:
    variants = Path(sys.argv[2]) if len(sys.argv) == 3 else data.with_name("variants.txt")
    runs = variants.read_text().splitlines()
    print("\nAdditional CU with each feature disabled")
    for feature in ["tight-base", "final-pair-expansion", "fold-shared"]:
        differences = []
        for kind in ["transfer", "withdrawal"]:
            head = runs.pop(0).split()
            if head[:2] != [feature, kind]:
                sys.exit(f"Missing {feature} {kind}")
            differences.append(int(head[2]) - records[kind]["baseline"])
            while runs:
                if runs.pop(0).endswith(" success"):
                    break
            else:
                sys.exit("Missing success")
        print(f"{feature:34} {differences[0]:+10,} {differences[1]:+10,}")
    if runs:
        sys.exit("Unexpected variant records")
