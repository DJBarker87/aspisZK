"""Check the PIN-6 receipts and produce the combined selection without compiling Lean."""
import argparse
import csv
from io import StringIO
from hashlib import sha256
from pathlib import Path
import re

here = Path(__file__).resolve().parent
v2 = here.parent
redo = v2 / "release1/results-pin6"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--src", type=Path, help="also check all 15 staged source files")
parser.add_argument("--out", type=Path, help="write the joined tables in a new directory")
args = parser.parse_args()
if not __debug__:
    raise SystemExit("Run without Python optimisation")


def rows(path):
    with path.open() as stream:
        yield from csv.reader(stream, delimiter="\t")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check_rows(path):
    return re.findall(r"^\| ([A-HN][0-9]+) \|", path.read_text().split("## Complete ledger", 1)[1], re.M)


prior = check_rows(v2 / "PARITY3.md")
assert len(prior) == len(set(prior)) == 82 and check_rows(v2 / "PARITY4.md") == prior
base = (redo / "source-revision.txt").read_text().strip()
assert base == "99a3fd1974ded7546480c4af01f661030b7d5a00"
revision = "a4cc253734ebcfe65a9cced3ce4074af0ef3ae58"
columns, *old = rows(redo / "runs-release1.tsv")
header, *new = rows(here / "SELECTION.tsv")
assert header == columns[1:] and len(old) == 2788 and len(new) == 15
selection = [["revision", *columns]] + [[base, *r] for r in old]
driver = digest(v2 / "retry5/Driver.lean")
assert any(r[:2] == ["run/join10", "Driver"] and r[-1] == driver for r in old)
raw = {Path(name).stem: h for h, name in
       (line.split() for line in (here / "raw.sha256").read_text().splitlines())}
for row in new:
    m = row[0]
    if m in ("Bounds", "Retry6"):
        package = "retry"
    elif m in ("Browser6", "Redirect6", "Pool6"):
        package = "join"
    else:
        package = "browser"
    if m in ("AspisV2Wrap4.Funs", "AspisV2Wrap4.Types"):
        assert raw[m.split(".")[-1]] == row[-1]
    if (here / (m + ".lean")).exists():
        assert digest(here / (m + ".lean")) == row[-1], m
    if args.src:
        assert digest(args.src / (m.replace(".", "/") + ".lean")) == row[-1], m
    selection.append([revision, package, *row])
seen = set()
for rev, package, module, status, wall, rss, swap, h in selection[1:]:
    assert (package, module) not in seen
    seen.add((package, module))
    assert status == swap == "0" and float(wall) >= 0 and int(rss) > 0
    assert re.fullmatch("[a-f0-9]{64}", h), module

audit = {}
allowed = set((redo / "axioms-union.tsv").read_text().splitlines())
assert len(allowed) == 86 and not allowed.intersection({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})
for table in ("audit10", "unify10", "audit11", "keys"):
    for name, value in rows(redo / ("axioms-" + table + ".tsv")):
        if name == "theorem":
            continue
        assert audit.setdefault(name, value) == value, name
assert len(audit) == 181 and set().union(*(set(v.split(", ")) for v in audit.values() if v)) == allowed
extra = {}
_, *added = rows(here / "HEADLINES.tsv")
for module, name, value in added:
    assert name not in audit and module in {"Driver", *(r[0] for r in new)}, name
    audit[name] = value
    diff = set(value.split(", ")) - allowed
    if diff:
        extra[name] = diff
assert len(added) == 129 and len(audit) == 310
entropy = {"getrandom.error.Error", "getrandom.fill"}
assert extra == {
    "V2.Retry5.driver_with_ranks_of_fill_ok": entropy,
    "V2.Retry5.driver_with_ranks_of_fill_err": entropy,
    "V2.Wrap4.client_wallet_driver_non_s2": {
        "AspisV2Client.f5w24_prover.wallet_driver.invoke",
        "AspisV2Client.f5w24_prover.wallet_driver.reserve_seed"},
}, extra
for pool in ("native", "spl"):
    assert set(audit[f"V2.Closeout.{pool}_pool6"].split(", ")) == allowed
expected = {name: h for h, name in
            (line.split() for line in (here / "combined.sha256").read_text().splitlines())}
tables = {}
for filename, data in (("SELECTION.tsv", selection),
                       ("HEADLINES.tsv", [("theorem", "axioms"), *sorted(audit.items())])):
    stream = StringIO()
    csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(data)
    tables[filename] = stream.getvalue().encode()
    assert sha256(tables[filename]).hexdigest() == expected[filename], filename
if args.out:
    args.out.mkdir()
    for filename, data in tables.items():
        (args.out / filename).write_bytes(data)
print("82 rows, 2788 replay and 15 focused receipts, 310 distinct declarations, 86 names per pool")
