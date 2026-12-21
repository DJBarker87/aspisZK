"""Calculate the PIN-4 front allowances and joint campaign bounds over rationals."""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model4"))
from work_grid import c, digest, model, terms

if not __debug__:
    raise RuntimeError("Enable assertions")

n = h = m = L = 2**20
D, T, P = 8*n, 3*n, 14*n
d = h + 5*m
setup = h + 10*L + 3*D + P
assert n == c.n and setup == 51_380_224


def allowance(k):
    u = 2972*n + setup + 57*k + 2*(T+k) + 3*(k+T)
    assert u == 3036*n + 62*k
    return u


def design(v, power):
    return min(F(1), F(v, 2**128)**power)


def scenarios(t):
    nf, salt = model.cr_bound(t+4), model.salt_cr_bound(t+6)
    yield "B=S", nf, salt, salt
    for power in (2, 1):
        b = design(t+6, power)
        yield f"B128^{power}", nf, salt, b
        # Sensitivity only. The Lean theorem fixes the first two curves.
        yield f"all128^{power}", design(t+4, power), b, b


def rows(k, q):
    u = allowance(k)
    t = q + u
    assert d <= t and t + 6 < 2**128
    # Only s and the five recovery terms are independent of the offer count.
    s, _, work = terms(q, 0)
    recovery = work["error"]
    assert s == q + 1124*n
    ops = 5912*s + 99014419355*k
    key = F(2*d*(t-d) + 2*d*d + 1 + k*h, c.p**6)
    assert key == F(2*d*t+1+k*h, c.p**6)
    for name, nf, salt, b in scenarios(t):
        routed = recovery + key + nf + salt + b
        joint = routed + nf + b
        assert joint == recovery + key + 2*nf + salt + 2*b
        if q == 2**96 and k == 2**40:
            assert ops == 468396896893198269258311244185600
            assert F(1, 2**67) < key < F(1, 2**66)
            assert recovery < F(659000012, 10**9 * 2**37)
            if name in ("B=S", "B128^2"):
                assert nf < F(1, 2**117) and salt < F(1, 2**115)
                assert b < F(1, 2**63)
                cap = 659000014 if name == "B=S" else 659000050
                assert joint < F(cap, 10**9 * 2**37)
                assert (joint/q)**5 < F(1, 2**668)
        if q == 2**128-u-7:
            assert recovery >= 1
        if q == 2**127:
            assert (joint < F(1, 2)) == (name == "B=S")
        def bits(x):
            return c.bits(x) if x < 1 else "saturated"
        def normal(x):
            if not q:
                return "undefined"
            return c.bits(x/q) if x < 1 else "saturated"
        yield [k, q, u, s, ops, name, bits(recovery), bits(key), bits(nf), bits(salt),
               bits(b), bits(routed), normal(routed), bits(joint), normal(joint),
               digest(routed), digest(joint)]


def render():
    buf = StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow("k Q u s extractor_ops scenario A_bits K_bits N_bits S_bits B_bits "
                 "routed_bits routed_normalised joint_bits joint_normalised "
                 "routed_uncapped_sha256 joint_uncapped_sha256".split())
    for k, u in ((n, 3248488448), (2**40, 68172904398848)):
        assert allowance(k) == u
        for q in (0, 1, 2**64, 2**96, 2**101, 2**102, 2**120, 2**127, 2**128-u-7):
            out.writerows(rows(k, q))
    return buf.getvalue().encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    path = HERE / "grid.csv"
    args = parser.parse_args()
    data = render()
    if args.write:
        path.write_bytes(data)
    if data != path.read_bytes():
        raise SystemExit("Front grid differs")
    print(len(data.splitlines()) - 1, "rows", sha256(data).hexdigest())
