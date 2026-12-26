"""Check the PIN-6 source receipts, axiom printouts and one-proof arithmetic."""
from argparse import ArgumentParser
from csv import DictReader
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
from math import comb, log2
from pathlib import Path
import re
import runpy

if not __debug__:
    raise SystemExit("Run without Python optimisation")
here = Path(__file__).resolve().parent
v = here.parent
parser = ArgumentParser()
parser.add_argument("--logs", type=Path, help="also compare a fresh check-one.sh directory")
args = parser.parse_args()


def rows(path):
    with path.open() as f:
        return list(DictReader(f, delimiter="\t"))


def names(text):
    result = [n.strip() for n in text.split(",") if n.strip()]
    assert len(result) == len(set(result))
    return set(result)


def audits(path):
    text = path.read_text()
    assert not re.search(r"error:|sorryAx|Lean.ofReduceBool|Lean.trustCompiler", text)
    matches = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.M)
    assert matches and len(matches) == len({n for n, _ in matches})
    return {n: names(ax) for n, ax in matches}


baseline = rows(v / "auditfix/axioms-pin6.tsv")
allowed = set().union(*(names(row["axioms"]) for row in baseline))
assert len(allowed) == 86
deps = rows(v / "closeout/SELECTION.tsv")[:9]
runs = rows(here / "runs.tsv")
assert [r["module"] for r in runs[:9]] == [r["module"] for r in deps]
assert len(runs) == 9 + len(list(here.glob("*.lean")))
assert {r["module"] for r in runs[9:]} == {p.stem for p in here.glob("*.lean")}
checked = {}
for i, row in enumerate(runs):
    assert row["source_revision"] == "db40a98e43bf6de42bdb9a56ed340d2cb94a54bb"
    module = row["module"]
    name = module.split(".")[-1]
    if i < 9:
        digest = deps[i]["source_sha256"]
    else:
        source = (here / (name + ".lean")).read_bytes()
        digest = sha256(source).hexdigest()
        assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b", source)
    assert digest == row["source_sha256"], name
    assert row["exit"] == row["swap"] == "0" and Decimal(row["wall_s"]) > 0
    assert 0 < int(row["peak_rss_kib"]) < 8 * 1024**2
    log = here / "evidence" / (name + ".log")
    if i >= 9 or name in ("Bounds", "Retry6"):
        actual = audits(log)
        if i >= 9:
            prints = re.findall(r"^#print axioms (\S+)", source.decode(), re.M)
            assert prints and len(actual) == len(prints)
            for full, short in zip(actual, prints):
                assert full.endswith("." + short), full
                assert actual[full] <= allowed, full
                checked[full] = actual[full]
    if args.logs:
        target, status, seconds, rss, swap, sha = (args.logs / (name + ".time")).read_text().split()
        assert target.replace("/", ".") == module and sha == digest
        assert status == swap == "0" and Decimal(seconds) > 0 and int(rss) > 0
        if log.exists():
            assert audits(args.logs / log.name) == audits(log)

for short in ("native_pool7", "spl_pool7", "native_pool7_general", "spl_pool7_general"):
    full = "V2.Closeout7." + short
    assert checked[full] == allowed, full
    print(full, "matches all", len(allowed), "names")
for group in (runs[9:], runs):
    print(len(group), "files,", sum(Decimal(r["wall_s"]) for r in group), "s,",
          max(int(r["peak_rss_kib"]) for r in group), "KiB peak, exit 0, zero swaps")
print(len(checked), "axiom printouts checked for new declarations")

# Reuse the exact rational field costs and independent privacy comparison.
a = runpy.run_path(str(v / "audit6/check.py"))
c = a["charges"]
submission = a["R"] + 9 * (c[2] + c[5]) + 5 * c[-1] + 1369 * c[0]
L = 1369
bound = a["factor"] * submission + Fraction(comb(L, 2) + L * (L + 1), 2**256)
assert submission * 2**133 < Fraction(997, 1000)
assert bound * 2**133 < 1
print("Negative log2 of the single-submission byte bound", -log2(bound))
