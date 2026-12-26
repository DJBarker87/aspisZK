"""Compare individual axiom declarations and check the numerical claims with integers."""
from csv import DictReader
from fractions import Fraction as F
from hashlib import sha256
from math import comb, log2
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without Python optimisation")
here = Path(__file__).resolve().parent
v = here.parent


def rows(path):
    with path.open() as f:
        return list(DictReader(f, delimiter="\t"))


def names(s):
    result = [name.strip() for name in s.split(",") if name.strip()]
    assert len(set(result)) == len(result)
    return set(result)


baseline = rows(v / "auditfix/axioms-pin6.tsv")
assert len(baseline) == len({r["theorem"] for r in baseline}) == 49
allowed = set().union(*(names(row["axioms"]) for row in baseline))
locations = rows(here / "axioms.tsv")
assert len(allowed) == len(locations) == 86
assert [r["name"] for r in locations] == sorted(allowed)
assert {r["name"] for r in locations if r["declaration"] == "Lean"} == {
    "propext", "Classical.choice", "Quot.sound"}
assert not allowed.intersection({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})
assert len(set(r["declaration"] for r in locations)) == 84
heads = {r["theorem"]: names(r["axioms"]) for r in rows(v / "closeout/HEADLINES.tsv")}
for module in ("Pool6", "Scope6", "Attempt6"):
    folder = v / "closeout" if module == "Pool6" else here
    src = (folder / (module + ".lean")).read_bytes()
    if module == "Pool6":
        row, = (r for r in rows(folder / "SELECTION.tsv") if r["module"] == module)
        digest = row["source_sha256"]
    else:
        target, status, wall, rss, swap, digest = (here / (module + ".time")).read_text().split()
        assert target == module and status == swap == "0" and float(wall) > 0 and int(rss) > 0
    assert sha256(src).hexdigest() == digest
    log = (here / (module + ".log")).read_text()
    actual = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M)
    expected = re.findall(r"^#print axioms (\S+)", src.decode(), re.M)
    assert len(actual) == len(expected) > 0
    if module == "Pool6":
        assert {"native_pool6", "spl_pool6"} <= set(expected)
        assert row["exit"] == row["swap"] == "0"
    for (name, ax), short in zip(actual, expected):
        assert name == ("V2.Closeout." if module == "Pool6" else "V2.Audit6.") + short
        observed = names(ax)
        assert observed <= allowed
        if module == "Pool6":
            assert observed == heads[name]
        if short in ("native_pool6", "spl_pool6"):
            for item in allowed:
                assert item in observed, (name, item)
            print(name, len(observed), "of", len(allowed))
    if module == "Attempt6":
        predicate = re.search(r"^def RefinesAttemptAt .*?\n\n", src.decode(), re.M | re.S).group()
        assert predicate in (v / "retry5/Bounds.lean").read_text()

# Sound/Charges.lean, Sound/Numbers.lean, Sound/Query.lean and P4/Schedule.lean.
p, radix = 2**31 - 1, 2**256
a = F(-(-radix // p**5), radix)
c = a / (1 - p*a)
x, y, z = 529212457110552515, 399246391137247107, 101599241861691146
H = F(comb(25487, 21), comb(2**21, 21))
L = 469
charges = [L*(3724*a)**2, 32*L*a, 10*L*a, 4*L*a, L*a, 270*L*a,
           comb(L, 2)*(1024*c)**3, (29*x+2*L)*a**2, 7*L*a,
           (y+6*L)*a**2, (z+6*L)*a**2, H, 40*a, a, 12*a]
R = sum(charges)
table = (v / "PROOF128.md").read_text().split("The sum R of the error column")[0]
shown = re.findall(r"^\| .*? \| (\d+\.\d{6}) \|$", table, re.M)[-15:]
assert [f"{-log2(q):.6f}" for q in charges] == shown
assert H**50 * 2**6681 < 1 and R**50 * 2**6677 < 1
read, submit = F(659, 1000*2**133), F(7, 10*2**133)
factor = max(1, (a*p**5)**58, (c*(p**5-p))**3)
assert max(charges) == H <= read and R <= submit
assert factor - 1 < F(1, 2**95)
assert f"{-log2(R):.6f}" == "133.546341"
assert (charges[7] + charges[9] + charges[10])**5 * 2**1231 < 1
assert (factor*read)**5 * 2**668 < 1 and submit**2 * 2**267 < 1
print("H, R (negative log2)", -log2(H), -log2(R))

# Exact comparisons for the pool and fresh-wallet statements.
e = F(620901, 10**45) + F(1, 2**211)
assert e**25 * 2**3256 < 1 < e**4 * 2**521
exhaustion = F(897443, 10**7)**8 + F(8, 2**70) + e
publication = exhaustion + F(620901, 10**45) + F(1, 2**179)
assert exhaustion < F(42078, 10**13) and publication < F(4208, 10**12)
print("privacy, negative log2", float(e), -log2(e))
print("fresh upper bounds", float(exhaustion), float(publication))

# PROOF128 arithmetic counts, separate from the metered wire extraction cost.
N = 2**21
fixed = 47_798_272 + 210_372
assert 447*N + fixed == 985_435_588
assert (45 + 402*222)*N + fixed == 187_300_613_572
assert 447*(F(256*N, 25488-255) + F(N, 2**260)) + fixed < 57_519_257
