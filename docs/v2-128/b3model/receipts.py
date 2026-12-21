"""Verify single-file Lean logs against regenerated sources and export portable rows."""
import argparse
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from stage import HERE, sources


def collect(logs, revision, write):
    rev = subprocess.check_output(["git", "rev-parse", "--verify", revision+"^{commit}"],
                                  cwd=HERE, text=True).strip()
    subprocess.run(["git", "diff", "--quiet", rev, "--", "*.lean", "stage.py",
                    "../d1sound", "../lean436", "../pin5", "../model", "../redirect",
                    "../redirect3", "../fgred"], cwd=HERE, check=True)
    checks = ["module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\taudits\twarnings\tsource_revision"]
    audits = ["module\tdeclaration\taxioms"]
    wall, peak = Decimal(0), 0
    for name, src in sources():
        target = "b3model." + name
        text = (logs / (target + ".log")).read_text()
        if re.search(r"sorryAx|: error|declaration uses 'sorry'", text):
            raise ValueError("Lean errors in " + target)
        expected = re.findall(r"^#print axioms (\S+)$", src, re.M)
        found = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)$",
                           text, re.M)
        if not expected or len(found) != len(expected):
            raise ValueError("Missing axiom report for " + target)
        for decl, (full, axioms) in zip(expected, found):
            if full != decl and not full.endswith("." + decl):
                raise ValueError("Wrong declaration " + full)
            if axioms and set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("Unexpected axiom for " + full)
            audits.append("\t".join([target, full, axioms.replace(" ", "") or "none"]))
        tag, module, status, sec, rss, swaps, digest = text.splitlines()[-1].split("\t")
        if (tag, module, status, swaps, digest) != ("STATS", target, "0", "0", sha256(src.encode()).hexdigest()):
            raise ValueError("Invalid compile receipt for " + target)
        if not re.fullmatch(r"[0-9]+\.[0-9]+", sec) or int(rss) <= 0:
            raise ValueError("Missing resource measurement for " + target)
        checks.append("\t".join([module, status, sec, rss, swaps, digest, str(len(expected)),
                                 str(text.count(": warning:")), rev]))
        wall += Decimal(sec)
        peak = max(peak, int(rss))
    for filename, rows in [("checks.tsv", checks), ("axioms.tsv", audits)]:
        path = HERE / filename
        output = "\n".join(rows) + "\n"
        if write:
            path.write_text(output)
        if path.read_text() != output:
            raise ValueError("Receipt differs for " + filename)
    print(f"source {rev}, {len(checks)-1} targets, {len(audits)-1} audits, "
          f"{wall} s, peak {peak} KiB, 0 swaps")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path)
    parser.add_argument("revision")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    collect(args.logs, args.revision, args.write)
