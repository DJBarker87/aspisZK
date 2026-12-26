"""Exact campaign costs for the two query budgets. Run with python3 -B."""
import sys
from fractions import Fraction as F
from math import log2
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
import p14_check

record = p14_check.numbers()
assert record == (root / "lean/P14-numbers.txt").read_text()


def entry(prefix):
    line, = (s for s in record.splitlines() if s.startswith(prefix))
    return F(line.rsplit(" = ", 1)[1])


n, q, u, m, N = 2**20, 2**96, 2**256, 151520064, 2**21
G = entry("geom sum")
f = (2**31 - 1)**5
sampling = n * (8 * (F(3, u) + F(29595, 2**496)) + 24576 * F(u % f, u)**2)
assert sampling == entry("nL (")
assert G <= F(109859241, 10**8)
for k in [0, n]:
    p = k
    r = q + 1369*k + 2**28*p
    c = F(n * (m*m + 200 * (1 + r + 2**28*n)), u)
    b1 = F((n*m)**2, u)
    b2 = F(126*n*r, u)
    b3 = 491*G*F(n*r, u)
    b4 = F(24*n*r * (3*(N//2)*r + (N-1) + N*n*m + N*r), u*u)
    total = c + sampling + b1 + b2 + b3 + b4
    if k == n:
        assert c == entry("nC (")
        assert total == entry("campaignBound at n = k = p = 2^20,")
    assert c < F(1, 2**132)
    assert F(620900, 10**45) < total < F(620901, 10**45) < F(1, 2**130)
    print(f"n={n} q={q} k=p={k} r={r} L={r+2**28*n}")
    for name, value in [("seed", c), ("sampling", sampling), ("B1", b1), ("B2", b2),
                        ("B3", b3), ("B4", b4), ("total", total)]:
        print(f"{name:9} {float(value):.16e} {-log2(value):.12f}")
        if name in ("seed", "total"):
            print(value)
