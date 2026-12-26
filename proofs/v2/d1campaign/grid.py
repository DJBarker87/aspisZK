"""Recompute the D1 campaign from rational bounds. Round only the logarithms."""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model4"))
from work_grid import c, digest, model, terms

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

n = h = m = 2**20
k = 2**40
D, T = 8*n, 3*n
d = h + 5*m
u = 2972*n + 57*k + (3*D+h+6*n) + 2*(T+k) + 3*(k+T)
assert (n, u) == (c.n, 68_172_885_524_480)


def submission():
    # Sound/Charges.lean, summing the fifteen tests. These are standalone
    # comparisons. All verifier reads are already included in the caller log.
    a, b = c.a, c.c
    x, y, z = 529212457110552515, 399246391137247107, 101599241861691146
    query = F(comb(25487, 21), comb(c.N, 21))
    total = (query + 152009*a + (469*3724**2 + 14*469 + 29*x+y+z)*a**2
             + 109746*(1024*b)**3)
    assert total <= F(7, 10*2**133)
    return total


def parts(q):
    t = q + u
    assert d <= t and t + 6 < 2**128
    s, _, work = terms(q, 0)
    # Only the 8246-cell privacy and pure-log terms from WORK apply here.
    components = {name: work[name] for name in
                  ("privacy", "coupling", "algebra", "birthday", "marked")}
    recovery = sum(components.values())
    assert recovery == work["error"]
    exclusion = F(2*d*(t-d) + 2*d*d + 1, c.p**6)
    comparison = F(k*h, c.p**6)
    key = exclusion + comparison
    assert key == F(2*d*t + 1 + k*h, c.p**6)
    nf = model.cr_bound(t+4)
    salt = model.salt_cr_bound(t+6)
    binding = salt  # Illustrative hypothesis for both opening games.
    redirect = recovery + key + nf + salt
    routed = redirect + binding
    union = routed + nf + binding
    assert union == recovery + key + 2*nf + salt + 2*binding
    if q == 2**96:
        assert c.read <= F(6590000001, 10**10 * 2**133)
        assert F(1, 2**67) < key < F(1, 2**66)
        assert nf < F(1, 2**117) and binding < F(1, 2**115)
        assert recovery < F(659000012, 10**9 * 2**37)
        assert union < F(659000014, 10**9 * 2**37)
        assert (union/q)**5 < F(1, 2**668)
        assert 5912*s + 99014419355*k == 468396896893198269258311244185600
    if q == 2**128-u-7:
        assert recovery >= 1
    return dict(**components, recovery=recovery, exclusion=exclusion,
                comparison=comparison, key=key, nullifier_each=nf,
                salt=salt, binding_each=binding, redirect=redirect,
                routed=routed, joint=union)


def render():
    buf = StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(["Q", "n", "k", "u", "s", "extractor_ops", "component",
                  "minus_log2_probability", "reported_work_bits", "exact_ratio_sha256"])
    for q in (0, 1, 2**64, 2**96, 2**120, 2**127, 2**128-u-7):
        s = q + 1124*n
        for name, term in parts(q).items():
            level = "saturated" if term >= 1 else c.bits(term)
            normal = "undefined" if q == 0 else "saturated"
            if q and term < 1:
                ratio = term / q
                # Limit standalone SHA reporting to the generic birthday scale.
                if name in ("birthday", "marked"):
                    ratio = max(ratio, F(1, 2**128))
                normal = c.bits(ratio)
            out.writerow([q, n, k, u, s, 5912*s + 99014419355*k, name,
                          level, normal, digest(term)])
    return buf.getvalue().encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = HERE / "grid.csv"
    data = render()
    if args.write:
        path.write_bytes(data)
    if data != path.read_bytes():
        raise SystemExit("D1 campaign grid differs")
    print("grid", sha256(data).hexdigest())
    print("standalone submission", c.bits(submission()), "per read", c.bits(c.read))
    print("log2 primitive allowance", c.bits(F(1, u)))
    print("log2 extraction operations", c.bits(F(1, 5912*(2**96+1124*n) + 99014419355*k)))
    print("log2 extraction primitive allowance", c.bits(F(1, 57*k)))


if __name__ == "__main__":
    main()
