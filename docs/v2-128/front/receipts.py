"""Check focused logs against a Git source revision and export portable receipts."""
import argparse
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
MODULES = ("Cache Depth Menu Sim Transcript Merkle Sha Batch Assemble Rows Lower "
           "Cost Adaptive Joint Example Fixture Bounds Audit Regression").split()


def collect(logs, revision):
    if set(MODULES) != {p.stem for p in HERE.glob("*.lean")}:
        raise ValueError("Incomplete module list")

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=HERE)

    rev = git("rev-parse", "--verify", revision + "^{commit}").decode().strip()
    checks = ["module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\taudits\trevision"]
    audits = ["module\tdeclaration\taxioms"]
    wall, peak = Decimal(0), 0
    for name in MODULES:
        target = "front." + name
        path = HERE / (name + ".lean")
        source = git("show", f"{rev}:docs/v2-128/front/{path.name}")
        if source != path.read_bytes():
            raise ValueError(f"Source differs from {rev} for {target}")
        expected = re.findall(r"^#print axioms (\S+)$", source.decode(), re.M)
        lines = (logs / (target + ".log")).read_text().splitlines()
        if not expected or len(lines) != len(expected)+1:
            raise ValueError("Unexpected diagnostics for " + target)
        for decl, line in zip(expected, lines[:-1]):
            if "." not in decl:
                decl = "V2Model.D1Route.Concrete." + decl
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
            if not match or match[1] != decl or set(match[2].split(", ")) - {
                    "propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("Unexpected axiom report for " + decl)
            audits.append("\t".join([target, decl, match[2].replace(" ", "")]))
        tag, module, status, sec, rss, swaps, digest = lines[-1].split("\t")
        if (tag, module, status, swaps, digest) != ("STATS", target, "0", "0", sha256(source).hexdigest()):
            raise ValueError("Invalid compile receipt for " + target)
        if not re.fullmatch(r"[0-9]+\.[0-9]+", sec) or int(rss) <= 0:
            raise ValueError("Missing resource measurement for " + target)
        checks.append("\t".join([module, status, sec, rss, swaps, digest, str(len(expected)), rev]))
        wall += Decimal(sec)
        peak = max(peak, int(rss))
    for filename, rows in [("checks.tsv", checks), ("axioms.tsv", audits)]:
        (HERE / filename).write_text("\n".join(rows) + "\n")
    print(f"source {rev}, {len(MODULES)} targets, {len(audits)-1} audits, "
          f"{wall} s, peak {peak} KiB, 0 swaps")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    collect(args.logs, args.revision)
