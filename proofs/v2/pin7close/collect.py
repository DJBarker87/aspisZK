"""Check receipts and compare Lean's axiom lists with both earlier selections."""
from pathlib import Path
from hashlib import sha256
import argparse
import csv
import os
import re
import subprocess

if not __debug__:
    raise SystemExit("Enable Python assertions")
here = Path(__file__).resolve().parent
v = here.parent
ap = argparse.ArgumentParser()
ap.add_argument("work", type=Path)
ap.add_argument("--focus", action="store_true")
ap.add_argument("--revision", required=True)
args = ap.parse_args()
work = args.work.resolve()
assert re.fullmatch("[a-f0-9]{40}", args.revision)


def parse(values):
    return frozenset(a.strip() for a in values.split(",") if a.strip())


def table(path):
    data = {}
    for row in csv.reader(path.open(), delimiter="\t"):
        if row[0] != "theorem":
            name, values = row
            assert name not in data
            data[name] = parse(values)
    return data


def prints(log):
    s = log.read_text()
    assert not re.search(r"sorryAx|uses 'sorry'|: error:|Lean.ofReduceBool|Lean.trustCompiler", s), log
    return [(name, parse(ax)) for name, ax in re.findall(
        r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", s, re.M)]


baseline = table(v / "auditfix/axioms-pin6.tsv")
allowed = frozenset().union(*baseline.values())
assert len(allowed) == 86 and len(baseline) == 49
reference = {}
for name in ("audit10", "audit11", "unify10", "keys"):
    other = table(v / f"release1/results-pin6/axioms-{name}.tsv")
    for t, value in other.items():
        assert reference.setdefault(t, value) == value
assert len(reference) == 181 and baseline.items() <= reference.items()
important = table(here / "audit/main.tsv")
assert len(important) == 39
observed = {}
receipt = []
selection = list(csv.reader((work / "selection.tsv").open(), delimiter="\t"))
assert len(selection) == (2020 if args.focus else 2829)
assert len({(p, m) for p, m, *_ in selection}) == len(selection)


def collect(p, m, digest, root):
    name = m.replace(".", "/")
    src = root / "src" / (name + ".lean")
    assert sha256(src.read_bytes()).hexdigest() == digest
    record = (root / "logs" / (name + ".time")).read_text().strip().split("\t")
    assert len(record) == 6 and record[0] == m and record[-1] == digest, record
    assert record[1] == record[4] == "0" and float(record[2]) > 0
    assert 0 < int(record[3]) < 8 * 1024**2
    assert (root / "lib" / (name + ".olean")).is_file()
    receipt.append([p, *record])
    entries = prints(root / "logs" / (name + ".log"))
    extra = p in ("jointwit", "closeout7", "pin21", "audit")
    if extra:
        assert len(entries) == len(re.findall(r"^#print axioms ", src.read_text(), re.M)), m
    # Within an open namespace Lean can abbreviate an axiom's name. Use
    # the original release audit modules for the fully qualified reports.
    audit = m in {"AuditClientTen", "AuditComplete11", "AuditUnify10", "AuditFresh10"} or p == "run/keys12"
    for t, names in entries:
        if extra or (audit and t in reference):
            assert names <= allowed, (t, sorted(names-allowed))
            assert observed.setdefault(t, names) == names, t


for p, m, digest, directory in selection:
    collect(p, m, digest, work / directory)
if not args.focus:
    a = Path(os.environ["AENEAS_LEAN"])
    libs = [work / d / "lib" for d in sorted({r[3] for r in selection} - {"pin5_base"})]
    tail = [work / "pin5_base/lib", Path(os.environ["BCHLINK_LIB"]), a / ".lake/build/lib/lean",
            *sorted(a.glob(".lake/packages/*/.lake/build/lib/lean"))]
    for src in sorted((here / "audit").glob("*.lean")):
        m = src.stem
        digest = sha256(src.read_bytes()).hexdigest()
        root = work / "audit" / m
        for d in ("src", "lib", "logs"):
            (root / d).mkdir(parents=True, exist_ok=True)
        (root / "lakefile.toml").write_text('name = "audit"\n')
        (root / "src" / src.name).write_bytes(src.read_bytes())
        lp = ([] if m == "AuditBase" else libs) + tail
        with (root / "logs" / (m + ".log")).open("wb") as log:
            subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryHigh=6G",
                "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0", "/usr/bin/time", "-o",
                f"logs/{m}.time", "-f", m + "\t%x\t%e\t%M\t%W\t" + digest, "env",
                "LEAN_PATH=" + ":".join(map(str, lp)), "lake", "env", "lean", "-j1", "-M7000",
                "-DElab.async=false", "-R", "src", "-o", f"lib/{m}.olean", f"src/{m}.lean"],
                stdout=log, stderr=subprocess.STDOUT, cwd=root, check=True)
        collect("audit", m, digest, root)
    for t, names in (reference | important).items():
        assert observed.get(t) == names, t
    assert baseline.items() <= observed.items()

for short in ("native_pool7", "spl_pool7", "native_pool7_general", "spl_pool7_general"):
    assert observed["V2.Closeout7." + short] == allowed
for short in ("joint_native", "joint_spl"):
    assert observed["V2.JointWitness." + short] == allowed
for name, names in observed.items():
    if name in reference:
        assert reference[name] == names, name
out = work / "evidence"
out.mkdir(exist_ok=True)
with (out / "runs.tsv").open("w") as f:
    print("package\tmodule\texit\twall_s\tpeak_rss_kib\tswap\tsource_sha256", file=f)
    for row in sorted(receipt):
        print(*row, sep="\t", file=f)
with (out / "axioms.tsv").open("w") as f:
    print("theorem\taxioms", file=f)
    for t, names in sorted(observed.items()):
        print(t, ", ".join(sorted(names)), sep="\t", file=f)
(out / "revision.txt").write_text(args.revision + "\n")
print(len(receipt), "times,", len(observed), "declarations,", len(allowed), "names,",
      max(int(r[4]) for r in receipt), "KiB maximum RSS, zero swaps")
