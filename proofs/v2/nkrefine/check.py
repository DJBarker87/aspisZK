"""Check V2-PIN-8 split-key refinement receipts, source hashes, axioms, and arithmetic."""
from argparse import ArgumentParser
from csv import DictReader
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
from math import comb, log2
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without Python optimisation")

here = Path(__file__).resolve().parent
v = here.parent
parser = ArgumentParser()
parser.add_argument("--logs", type=Path, help="also compare a fresh check_one.sh logs directory")
args = parser.parse_args()


def rows(path: Path):
    with path.open() as f:
        return list(DictReader(f, delimiter="\t"))


def names(text: str):
    result = [n.strip() for n in text.split(",") if n.strip()]
    assert len(result) == len(set(result))
    return set(result)


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def audits(path: Path):
    text = path.read_text()
    assert not re.search(r"error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler", text), path
    assert not re.search(r"/Users/|/home/", text), path
    matches = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.M)
    assert len(matches) == len({n for n, _ in matches}), path
    return {n: names(ax) for n, ax in matches}


baseline_rows = rows(v / "auditfix/axioms-pin6.tsv")
allowed = set().union(*(names(r["axioms"]) for r in baseline_rows))
assert len(allowed) == 86

runs = rows(here / "runs.tsv")
lean_files = sorted(p.stem for p in here.glob("*.lean"))
assert len(runs) == len(lean_files) == 12
assert {r["module"].split(".")[-1] for r in runs} == set(lean_files)

checked = {}
all_used = set()
for row in runs:
    mod = row["module"]
    name = mod.split(".")[-1]
    src = (here / f"{name}.lean").read_bytes()
    digest = sha256(src).hexdigest()
    assert digest == row["source_sha256"], name
    code = strip_comments(src.decode())
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", code), name
    assert row["exit"] == row["swap"] == "0" and Decimal(row["wall_s"]) > 0, name
    assert 0 < int(row["peak_rss_kib"]) < 8 * 1024**2, name

    tfile = here / "evidence" / f"nkrefine__{name}.time"
    lfile = here / "evidence" / f"nkrefine__{name}.log"
    target, status, seconds, rss, swap, sha = tfile.read_text().strip().splitlines()[-1].split("\t")
    assert target.replace("/", ".") == mod and sha == digest
    assert status == swap == "0" and seconds == row["wall_s"] and rss == row["peak_rss_kib"]

    actual = audits(lfile)
    prints = re.findall(r"^#print axioms (\S+)", code, re.M)
    assert len(actual) == len(prints), (name, len(actual), len(prints))
    for full, short in zip(actual, prints):
        assert full.endswith("." + short) or full == short, (full, short)
        assert actual[full] <= allowed, (full, actual[full] - allowed)
        checked[full] = actual[full]
        all_used |= actual[full]

    if args.logs:
        t2 = (args.logs / f"nkrefine__{name}.time").read_text().strip().splitlines()[-1].split("\t")
        assert t2[0].replace("/", ".") == mod and t2[1] == "0" and t2[4] == "0" and t2[5] == digest
        assert audits(args.logs / f"nkrefine__{name}.log") == actual

# Verify axioms.tsv matches evidence logs verbatim
ax_rows = rows(here / "axioms.tsv")
assert len(ax_rows) == len(checked)
for r in ax_rows:
    axs = names(r["axioms"])
    assert checked[r["theorem"]] == axs and int(r["axiom_count"]) == len(axs)

# Verify manifest.sha256
for line in (here / "manifest.sha256").read_text().strip().splitlines():
    h, rel = line.split("  ", 1)
    assert sha256((here / rel).read_bytes()).hexdigest() == h, rel

# Check headline theorems exist and stay strictly within the 86-name baseline
headlines = [
    "V2.NKRefine.Verifier.verifier_pin8_accepts_implies_acceptsNK",
    "V2.NKRefine.Verifier.verifier_pin8_extracts_nk",
    "V2.NKRefine.WalletCode.WalletCodeNK.budget",
    "V2.NKRefine.WalletCode.WalletCodeNK.marginal_privacy",
    "V2.NKRefine.WalletCode.WalletCodeNK.wallet_privacy",
    "V2.NKRefine.WalletCode.WalletCodeNK.browser_privacy",
    "V2.NKRefine.PoolCode.PoolCodeRuntimeNK.toPoolRuntimeNK",
    "V2.NKRefine.Closeout8.pool8_code",
    "V2.NKRefine.Closeout8.native_pool8_general_code",
    "V2.NKRefine.Closeout8.spl_pool8_general_code",
    "V2.NKRefine.Closeout8.single8_code",
    "V2.NKRefine.Closeout8.native_pool8_code",
    "V2.NKRefine.Closeout8.spl_pool8_code",
]
for h in headlines:
    assert h in checked and checked[h] <= allowed, h

total_wall = sum(Decimal(r["wall_s"]) for r in runs)
peak_rss = max(int(r["peak_rss_kib"]) for r in runs)
print(f"{len(runs)} modules, {total_wall} s total, {peak_rss:,} KiB peak RSS, exit 0, zero swaps")
print(f"{len(checked)} #print axioms entries checked; {len(all_used)}/{len(allowed)} baseline names used, 0 extra")

# Check single-submission NK privacy arithmetic (D_NK(1, 1369) + 2^-211 < 2^(-3256/25))
r_max = 1369
d_nk_1 = Fraction(r_max + 2789, 2**155) + Fraction(151_520_000, 2**256)
priv_total = d_nk_1 + Fraction(1, 2**211)
assert priv_total**25 < Fraction(1, 2**3256)
print(f"Single-submission NK privacy distance: 2^({log2(priv_total):.6f}) < 2^(-130.24)")
