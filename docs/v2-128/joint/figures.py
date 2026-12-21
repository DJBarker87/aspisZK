"""Recompute the joint campaign bounds from exact fractions in the B3 and work grids.

Primary rows use the linear attack-work curve R_M(v) = min(1, v / 2^M) for the five
fixed-permutation Poseidon2-24 searches, the p^5-scaled linear curve, and the exact
ideal-permutation curves (crBound and saltCRBound). Superseded quadratic rows from
JOINT.md are retained with a quad_ prefix for comparison.
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b3model"))
from grid import allowance, c, digest, h, m, model, n, privacy, terms

if not __debug__:
    raise RuntimeError("Enable assertions")


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 30
        return format(Decimal(x.numerator) / Decimal(x.denominator), ".16e")


def work_bits(x, q):
    return c.bits(x / q)


def figures():
    q, k = 2**96, 2**40
    u = allowance("front", k)
    t = q + u
    s, _, work = terms(q, 0)
    assert n == h == m == 2**20 and u == 68172904398848
    assert s == q + 1124*n and h + 5*m <= t and t + 6 < 2**128
    d = privacy(q)
    key = Fraction(2*(h + 5*m)*t + 1 + k*h, c.p**6)
    names = ("coupling", "algebra", "birthday", "marked")
    assert work["birthday"] == Fraction(s*(s-1), 2**257)
    assert work["marked"] == Fraction(s*(s+1), 2**256)
    recovery = d + sum(work[name] for name in names)

    def row(name, x, wb=None):
        w = "" if wb is None else wb
        return f"{name}\t{decimal(x)}\t{c.bits(x)}\t{w}\t{digest(x)}"

    yield "term\tvalue\tnegative_log2\twork_normalised_bits\thex_ratio_sha256"
    for name in names:
        yield row(name, work[name])
    yield row("privacy", d)
    yield row("recovery", recovery)
    yield row("key", key)

    # Linear attack-work curves R_M(v) = min(1, v / 2^M)
    for level, lo, hi in (
        (128, Fraction(1, 2**30), Fraction(627574219, 10**9 * 2**29)),
        (155, Fraction(0), Fraction(659001300, 10**9 * 2**37)),
    ):
        serial = min(Fraction(1), Fraction(t + 4, 2**level))
        other = min(Fraction(1), Fraction(t + 6, 2**level))
        searches = 2*serial + 3*other
        total = d + min(Fraction(1), recovery + key + searches)
        assert lo < total < hi
        yield row(f"linear_serial{level}", serial)
        yield row(f"linear_other{level}", other)
        yield row(f"linear_searches{level}", searches)
        yield row(f"linear_joint{level}", total, work_bits(total, q))

    # Linear attack-work curve with 2 openings only on R_128 and 3 searches ideal
    cr4 = model.cr_bound(t + 4)
    salt6 = model.salt_cr_bound(t + 6)
    lin128_6 = min(Fraction(1), Fraction(t + 6, 2**128))
    open2_searches = 2*cr4 + salt6 + 2*lin128_6
    open2_total = d + min(Fraction(1), recovery + key + open2_searches)
    yield row("linear128_open2_searches", open2_searches)
    yield row("linear128_open2_joint", open2_total, work_bits(open2_total, q))

    # Linear attack-work curve scaled to p^5
    p5_4 = min(Fraction(1), Fraction(t + 4, c.p**5))
    p5_6 = min(Fraction(1), Fraction(t + 6, c.p**5))
    p5_searches = 2*p5_4 + 3*p5_6
    p5_total = d + min(Fraction(1), recovery + key + p5_searches)
    yield row("linear_p5_searches", p5_searches)
    yield row("linear_p5_joint", p5_total, work_bits(p5_total, q))

    # Exact ideal-permutation curves (crBound and saltCRBound)
    ideal_searches = 2*cr4 + 3*salt6
    ideal_total = d + min(Fraction(1), recovery + key + ideal_searches)
    assert ideal_total < Fraction(659000014, 10**9 * 2**37)
    assert cr4 <= min(Fraction(1), Fraction(t + 4, 2**155))
    assert salt6 <= min(Fraction(1), Fraction(t + 6, 2**155))
    yield row("ideal_cr4", cr4)
    yield row("ideal_salt6", salt6)
    yield row("ideal_searches", ideal_searches)
    yield row("ideal_joint", ideal_total, work_bits(ideal_total, q))

    # Ratios resolving the 4.5x saltCRBound vs birthday-155 gap
    quad4 = Fraction(t + 4, 2**155)**2
    quad6 = Fraction(t + 6, 2**155)**2
    assert quad6 < salt6 < Fraction(450000003, 10**8) * quad6
    assert quad4 < cr4 < Fraction(100000001, 10**8) * quad4
    assert salt6 / lin128_6 < Fraction(1, 2**83)

    # Superseded quadratic curves from JOINT.md retained for comparison
    for level, cap in ((128, 659000100), (155, 659000014)):
        serial = Fraction(t + 4, 2**level)**2
        other = Fraction(t + 6, 2**level)**2
        searches = 2*serial + 3*other
        total = d + min(Fraction(1), recovery + key + searches)
        assert total < Fraction(cap, 10**9 * 2**37)
        yield row(f"quad_searches{level}", searches)
        yield row(f"quad_joint{level}", total, work_bits(total, q))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    out = "\n".join(figures()) + "\n"
    if parser.parse_args().check and (HERE / "figures.tsv").read_text() != out:
        raise SystemExit("Joint figures differ")
    print(out, end="")
