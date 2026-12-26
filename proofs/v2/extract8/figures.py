"""Evaluate the conditional PIN-5 bound with exact rational arithmetic."""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b3model"))
from grid import allowance, c, digest, h, m, n, privacy, terms

if not __debug__:
    raise RuntimeError("Enable assertions")


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 65
        return format(Decimal(x.numerator) / Decimal(x.denominator), ".48e")


def figures():
    q, k, p = 2**96, 2**20, c.p
    assert n == h == m == k and p == 2**31 - 1
    u = allowance("front", k)
    s, _, work = terms(q, 0)
    assert u == 3248488448 and s == q + 1124*n
    reserve = 8769*s + 141981181480*k + k*(18334*n + 3)
    t = q + u + reserve
    d = h + 5*m
    assert d <= t and t + 52 < 2**128
    abort = F(h, p**10)
    pairs = F(k*h, p**6)
    gap = abort + pairs
    assert F(1, 2**146) < gap < F(1, 2**145)
    key = F(2*d*t + 1 + k*h, p**6)
    distance = privacy(q)
    overhead = sum(work[j] for j in ("coupling", "algebra", "birthday", "marked"))
    recovery = distance + overhead
    assert recovery == work["error"] - work["privacy"] + distance

    def row(name, x, normalise=False):
        norm = c.bits(x / q) if normalise else ""
        return f"{name}\t{decimal(x)}\t{c.bits(x)}\t{norm}\t{digest(x)}"

    yield "term\tvalue\tnegative_log2\twork_normalised_bits\thex_ratio_sha256"
    for name, x in (("u", u), ("reserve", reserve), ("t", t), ("abort", abort),
                    ("pairs", pairs), ("gap", gap), ("ideal_key", key),
                    ("owner", key + gap), ("privacy", distance)):
        yield row(name, F(x))
    for name in ("coupling", "algebra", "birthday", "marked"):
        yield row(name, work[name])
    yield row("recovery", recovery, True)
    yield row("recovery_plus_gap", recovery + gap, True)
    yield row("recovery_plus_owner", recovery + key + gap, True)
    for level in (128, 155):
        def curve(extra):
            return min(F(1), F(t + extra, 2**level))

        five = 2*curve(4) + 3*curve(6)
        history = curve(52) + curve(6) + curve(3)
        assert five + history == F(8*t + 87, 2**level)
        failure = min(1, recovery + key + five + gap + history)
        joint = distance + failure
        assert failure < 1 and joint - (distance + recovery + key + five + history) == gap
        if level == 128:
            assert F(16335397, 10**12) < joint < F(16335403, 10**12)
        else:
            assert F(49166534, 10**19) < joint < F(49166535, 10**19)
        yield row(f"eight_searches_{level}", five + history)
        yield row(f"failure_{level}", failure, True)
        yield row(f"joint_{level}", joint, True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    data = "\n".join(figures()) + "\n"
    if parser.parse_args().check and data != (HERE / "figures.tsv").read_text():
        raise SystemExit("Extract8 figures differ")
    print(data, end="")
