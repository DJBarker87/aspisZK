"""Recompute the charged campaign bounds from exact fractions in the B3 and work grids."""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b3model"))
from grid import allowance, c, digest, h, m, n, privacy, terms

if not __debug__:
    raise RuntimeError("Enable assertions")


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 30
        return format(Decimal(x.numerator) / Decimal(x.denominator), ".16e")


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

    def row(name, x):
        return f"{name}\t{decimal(x)}\t{c.bits(x)}\t{digest(x)}"

    yield "term\tvalue\tnegative_log2\thex_ratio_sha256"
    for name in names:
        yield row(name, work[name])
    yield row("privacy", d)
    yield row("recovery", recovery)
    yield row("key", key)
    batch = 5912*s + 99014419355*k
    reserve = batch + k*(6112*n + 2)
    assert batch == 468396896893198269258311244185600
    assert reserve == 468396896900244925496667316158464
    shifted = t + reserve
    assert shifted + 52 < 2**128
    routed = Fraction(2*(h + 5*m)*shifted + 1 + k*h, c.p**6)
    yield row("charged_key", routed)
    for level, cap in ((128, 2743000000), (155, 659008280)):
        serial = Fraction(t+4, 2**level)**2
        other = Fraction(t+6, 2**level)**2
        searches = 2*serial + 3*other
        total = d + min(1, recovery + key + searches)

        def price(check):
            return min(1, Fraction(shifted+check, 2**level)**2)

        five = 2*price(4) + 3*price(6)
        history = price(52) + price(6) + price(3)
        charged = d + min(1, recovery + routed + five + history)
        assert charged < Fraction(cap, 10**9 * 2**37)
        assert charged - total == (routed - key) + (five - searches) + history
        yield row(f"previous{level}", total)
        yield row(f"five{level}", five)
        yield row(f"history{level}", history)
        yield row(f"charged{level}", charged)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    out = "\n".join(figures()) + "\n"
    if parser.parse_args().check and (HERE / "figures.tsv").read_text() != out:
        raise SystemExit("History figures differ")
    print(out, end="")
