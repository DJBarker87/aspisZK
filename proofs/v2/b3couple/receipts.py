"""Export the results of the individual Lean checks from the build directory."""
import argparse
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re

def collect(revision):
    if not re.fullmatch("[a-f0-9]{40}", revision):
        raise ValueError("Supply the full source commit")
    checks = ["module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\taudits\twarnings"]
    audits = ["module\tdeclaration\taxioms"]
    sources = Path("sources.sha256").read_text()
    wall, peak, seen = Decimal(0), 0, set()
    for row in sources.splitlines():
        digest, path = row.split()
        target = ".".join(Path(path).relative_to("src").with_suffix("").parts)
        src = Path(path).read_text()
        if target in seen or sha256(src.encode()).hexdigest() != digest:
            raise ValueError(path)
        seen.add(target)
        log = Path("logs", target + ".log").read_text()
        if re.search(r"sorryAx|error:|declaration uses 'sorry'", log):
            raise ValueError(target)
        stats = re.findall(r"^STATS\t(.+)$",log,re.M)
        if len(stats) != 1:
            raise ValueError(target)
        name, status, sec, rss, swaps, actual = stats[0].split("\t")
        if (name, status, swaps, actual) != (target, "0", "0", digest):
            raise ValueError(stats)
        expected = re.findall(r"^#print axioms (\S+)", src, re.M)
        found = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$",
                           log, re.M)
        if len(found) != len(expected):
            raise ValueError("Incomplete axiom audit of " + name)
        for k, (decl, axioms) in zip(expected, found):
            if decl != k and not decl.endswith("." + k):
                raise ValueError((decl, k))
            names = "".join(axioms.split())
            if names and set(names.split(",")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError((decl, names))
            audits.append("\t".join((target, decl, names or "none")))
        checks.append(stats[0] + f"\t{len(found)}\t{log.count(': warning:')}")
        wall += Decimal(sec)
        peak = max(peak, int(rss))
    out = Path("report")
    out.mkdir(exist_ok=True)
    results = [f"source {revision}", f"targets {len(seen)}", f"audits {len(audits)-1}",
               f"sum_wall_seconds {wall}", f"peak_rss_KiB {peak}", "swaps 0",
               f"sha256 {sha256(sources.encode()).hexdigest()}  sources.sha256"]
    for name, lines in (("checks.tsv", checks), ("axioms.tsv", audits)):
        data = ("\n".join(lines)+"\n").encode()
        (out/name).write_bytes(data)
        results.append(f"sha256 {sha256(data).hexdigest()}  {name}")
    (out/"results.txt").write_text("\n".join(results)+"\n")
    print(*results, sep="\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("revision")
    collect(cli.parse_args().revision)
