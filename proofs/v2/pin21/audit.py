"""Rebuild the source list, check focused timings and compare named axioms."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

if not __debug__:
    raise SystemExit("Enable Python assertions")
p = Path(__file__).resolve().parent
receipts = p / "receipts"
parser = argparse.ArgumentParser()
parser.add_argument("--collect", type=Path, help="directory containing joint/logs")
args = parser.parse_args()


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def union(table):
    return {a for r in table for a in r["axioms"].split(", ") if a}


def audit(src):
    pinned = {name[:-5]: sha for sha, name in (line.split() for line in
              (p / "joint.sha256").read_text().splitlines()) if name != "AspisV2Prover/Funs.lean"}
    expected = []
    for f in sorted(src.glob("*.lean")):
        pinned[f.stem] = sha256(f.read_bytes()).hexdigest()
        scope = []
        for line in f.read_text().splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            if line.startswith("end ") and scope:
                assert scope.pop() == line.split()[1]
            if line.startswith("#print axioms "):
                expected.append(".".join([*scope, line.split()[2]]))
    assert expected
    times = receipts / "joint.tsv"
    ax = receipts / "axioms.tsv"
    if args.collect:
        logs = args.collect / "joint/logs"
        lines = ["target\texit\twall_s\tpeak_rss_kib\tswap\tsource_sha256"]
        names = {}
        for m in sorted(pinned):
            lines.append((logs / (m + ".time")).read_text().strip())
            txt = (logs / (m + ".log")).read_text()
            assert not re.search(r"sorryAx|uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler|: error:", txt)
            for name, used in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.M):
                assert name not in names
                names[name] = ", ".join(sorted(a.strip() for a in used.split(",")))
        times.write_text("\n".join(lines) + "\n")
        ax.write_text("theorem\taxioms\n" + "".join(f"{n}\t{a}\n" for n, a in sorted(names.items())))
    measured = rows(times)
    assert len(measured) == len(pinned)
    assert {r["target"]: r["source_sha256"] for r in measured} == pinned
    for r in measured:
        assert r["exit"] == r["swap"] == "0" and float(r["wall_s"]) > 0
        assert 0 < int(r["peak_rss_kib"]) < 8 * 1024**2
    audit_rows = rows(ax)
    assert sorted(r["theorem"] for r in audit_rows) == sorted(expected)
    baseline = union(rows(p.parent / "auditfix/axioms-pin6.tsv"))
    used = union(audit_rows)
    assert len(baseline) == 86 and used <= baseline, sorted(used - baseline)
    print(f"{len(measured)} modules, {len(audit_rows)} theorems, {len(used)} of {len(baseline)} baseline names")


with tempfile.TemporaryDirectory(dir=p.parent, prefix=".opening-reproduce-7.") as tmp:
    src = Path(tmp) / "joint/src"
    src.mkdir(parents=True)
    subprocess.run(["bash", p / "proofs.sh", "--sources-only"], cwd=tmp, check=True)
    audit(src)
