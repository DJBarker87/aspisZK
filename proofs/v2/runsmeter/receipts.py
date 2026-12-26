"""Validate the seven single-file Lean logs and emit portable evidence."""
import argparse
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
MODULES = "Oracle Search Tables Receipts Budget Example Audit".split()
NAMESPACE = "V2Model.D1Route.RunsMeter."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def collect(logs, revision):
    rev = subprocess.check_output(
        ["git", "rev-parse", "--verify", revision + "^{commit}"], cwd=HERE, text=True
    ).strip()
    checks = ["module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\taudits"]
    axioms = ["module\tdeclaration\taxioms"]
    wall, rss, swaps = Decimal(0), 0, 0
    for name in MODULES:
        module = "runsmeter." + name
        source = (HERE / (name + ".lean")).read_bytes()
        blob = rev + ":docs/v2-128/runsmeter/" + name + ".lean"
        if subprocess.check_output(["git", "show", blob], cwd=HERE) != source:
            raise ValueError("Source revision mismatch for " + name)
        expected = re.findall(r"^#print axioms (\S+)$", source.decode(), re.M)
        lines = (logs / (module + ".log")).read_text().splitlines()
        if not expected or len(lines) != len(expected) + 1:
            raise ValueError("Unexpected diagnostics or missing audits for " + name)
        for decl, line in zip(expected, lines[:-1]):
            if "." not in decl:
                decl = NAMESPACE + decl
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
            if not match or match[1] != decl or set(match[2].split(", ")) - STANDARD:
                raise ValueError("Failed axiom audit for " + decl)
            axioms.append("\t".join([module, decl, match[2].replace(" ", "")]))
        label, target, status, sec, peak, count, digest = lines[-1].split("\t")
        if (label, target, status, digest) != ("STATS", module, "0", sha256(source).hexdigest()):
            raise ValueError("Invalid compile receipt for " + name)
        if not re.fullmatch(r"[0-9]+\.[0-9]+", sec) or int(peak) <= 0 or int(count) != 0:
            raise ValueError("Invalid resource record for " + name)
        checks.append("\t".join([module, status, sec, peak, count, digest, str(len(expected))]))
        wall += Decimal(sec)
        rss = max(rss, int(peak))
        swaps += int(count)
    for filename, rows in [("checks.tsv", checks), ("axioms.tsv", axioms)]:
        (HERE / filename).write_text("\n".join(rows) + "\n")
    print(f"source {rev}, {len(MODULES)} targets, {len(axioms)-1} audits, "
          f"{wall} s, peak {rss} KiB, {swaps} swaps")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    collect(args.logs, args.revision)
