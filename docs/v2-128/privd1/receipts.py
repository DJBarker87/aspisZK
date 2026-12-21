"""Verify each focused compiler log and record the checked source revision."""
import hashlib
import re
import subprocess
import sys
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORDER = "Condition Bounds Paths Campaign Adaptive Example Exact Distance".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=HERE)


def collect(logs, ref):
    rev = git("rev-parse", "--verify", ref + "^{commit}").decode().strip()
    checks = ["module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\taudits"]
    axioms = ["module\tdeclaration\taxioms"]
    elapsed, peak = Decimal(0), 0
    if set(ORDER) != {p.stem for p in HERE.glob("*.lean")}:
        raise ValueError("Incomplete target list")
    for name in ORDER:
        module = "privd1." + name
        src = (HERE / (name + ".lean")).read_bytes()
        if git("show", rev + ":docs/v2-128/privd1/" + name + ".lean") != src:
            raise ValueError("Revision mismatch in " + module)
        log = (logs / (module + ".log")).read_text()
        if re.search("warning:|error:|error\\(|sorryAx", log):
            raise ValueError(module)
        stats, = re.findall(r"^STATS\t(.*)$", log, re.M)
        target, status, sec, rss, swap, sha = stats.split("\t")
        if (target, status, swap, sha) != (module, "0", "0", hashlib.sha256(src).hexdigest()):
            raise ValueError(stats)
        elapsed += Decimal(sec)
        peak = max(peak, int(rss))
        reports = re.findall(
            r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            log, re.M)
        expected = re.findall(r"^#print axioms (\S+)", src.decode(), re.M)
        if not expected or len(expected) != len(reports):
            raise ValueError("Missing reports for " + module)
        for decl, (full, names) in zip(expected, reports):
            values = [s.strip() for s in names.split(",") if s.strip()]
            if not (full == decl or full.endswith("." + decl)) or set(values) - ALLOWED:
                raise ValueError((decl, full, values))
            axioms.append("\t".join((module, full, ",".join(values) or "none")))
        checks.append(stats + "\t" + str(len(reports)))
    result = [f"source {rev}", f"targets {len(ORDER)}", f"audits {len(axioms)-1}",
              f"sum_wall_seconds {elapsed}", f"peak_rss_KiB {peak}", "swaps 0"]
    for name, rows in [("checks.tsv", checks), ("axioms.tsv", axioms)]:
        data = ("\n".join(rows) + "\n").encode()
        (HERE / name).write_bytes(data)
        result.append(f"sha256 {hashlib.sha256(data).hexdigest()}  {name}")
    summary = "\n".join(result) + "\n"
    (HERE / "results.txt").write_text(summary)
    print(summary, end="")


if __name__ == "__main__":
    collect(Path(sys.argv[1]), sys.argv[2])
