"""Recompute the PIN-5 model estimates and round each upper bound upwards."""
from argparse import ArgumentParser
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b3model"))
from grid import allowance, c, digest, h, m, n, privacy, terms

if not __debug__:
    raise RuntimeError("Enable assertions")


def ceiling(x):
    with localcontext() as ctx:
        ctx.prec = 10
        ctx.rounding = ROUND_CEILING
        value = Decimal(x.numerator) / Decimal(x.denominator)
        assert F(value.next_minus()) < x <= F(value)
        return format(value, ".9e")


def log_upper(x):
    # Enclose both correctly rounded natural logs and the input ratio.
    assert x > 0
    if x == 1:
        return "0.000000000"
    if x == F(1, 2**96):
        return "-96.000000000"
    with localcontext() as ctx:
        ctx.prec = 70
        value = Decimal(x.numerator) / Decimal(x.denominator)
        a = value.next_plus().ln().next_plus()
        b = Decimal(2).ln()
        b = b.next_plus() if a < 0 else b.next_minus()
        ctx.rounding = ROUND_CEILING
        return format(a/b, ".9f")


def figures():
    q, k, p = 2**96, 2**20, c.p
    assert n == h == m == k and p == 2**31-1
    u = allowance("front", k)
    s, _, work = terms(q, 0)
    assert u == 3248488448 and s == q + 1124*n
    reserve = 8769*s + 141981181480*k + k*(18334*n + 3)
    t = q + u + reserve
    headroom = 16*h + 64*k + 64
    assert headroom == 83886144 and t + headroom < 2**128
    d = h + 5*m
    assert d <= t and t + max(k, 52) < 2**128
    abort = F(h, p**10)
    generic = F(2*d*t + 1 + k*h, p**6)
    distance = privacy(q)
    overhead = sum(work[j] for j in ("coupling", "algebra", "birthday", "marked"))
    recovery = distance + overhead
    assert recovery == work["error"] - work["privacy"] + distance
    assert recovery < F(4794856150, 10**21)

    def row(name, x):
        return f"{name}\t{ceiling(x)}\t{log_upper(x)}\t{log_upper(x/q)}\t{digest(x)}"

    yield "term\tupper\tlog2_upper\tlog2_per_Q_upper\thex_ratio_sha256"
    for name, x in (("zero_key", abort), ("generic", generic), ("privacy", distance)):
        yield row(name, x)
    for name in ("coupling", "algebra", "birthday", "marked"):
        yield row(name, work[name])
    yield row("recovery", recovery)
    for level in (128, 155):
        def curve(extra):
            return min(F(1), F(t + extra, 2**level))

        # A joint test adds distance outside the probability cap.
        # Also report the earlier formula with only the target factor restored.
        for prefix, owner in (
            ("", abort + h*(curve(headroom) + curve(headroom))),
            ("factor_only_", abort + generic + h*curve(k)),
        ):
            eps = min(F(1), owner + curve(4))
            remaining = curve(4) + 4*curve(6) + curve(52) + curve(3)
            failure = min(F(1), recovery + eps + remaining)
            joint = distance + failure
            assert failure == min(F(1), recovery + owner + F(8*t + 87, 2**level))
            assert (eps == failure == 1) == (level == 128)
            assert joint/q > F(1, 2**128)
            for name, x in (("owner", min(F(1), owner)), ("eps", eps),
                            ("failure", failure), ("joint", joint)):
                yield row(f"{prefix}{name}_{level}", x)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    data = "\n".join(figures()) + "\n"
    if parser.parse_args().check and data != (HERE / "figures.tsv").read_text():
        raise SystemExit("Extract10 figures differ")
    print(data, end="")
