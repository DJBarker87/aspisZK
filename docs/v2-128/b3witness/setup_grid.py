"""Exact rational sensitivity grid for parameterized setup allowances (L, P)."""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model4"))
from work_grid import c, digest, model, pin3, terms

if not __debug__:
    raise RuntimeError("Enable assertions")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(50000)

N = h = m = 2**20
D_DEP, T_TAR = 8 * N, 3 * N
OFFERS = 2**40
U, NN, f_ord = c.M, c.N, c.p**5
draws = 21345 + 4 * (811 - 809) + 8246
internal = 8 * (9 * NN - 3 + 2 * (draws + 3072) + 245 + 64)


def b3_privacy(r):
    loss = 8 * (F(3, U) + F(draws, 2**496)) + 24576 * F(U % f_ord, U) ** 2
    secret = N * (internal**2 + 200 * (1 + r + 2**28 * N))
    pairs = (N * internal) ** 2 + (126 + 491 * c.geom) * N * r
    cross = 24 * N * ((5 * NN // 2) * r * r + (NN - 1) * r + NN * r * N * internal)
    res = N * loss + (secret + pairs) / U + F(cross, U**2)
    assert res == pin3.campaign(draws - 21345, N, r, 0, 0)
    return res


REGIMES = [
    ("baseline_14n", N, 14 * N),
    ("depth_5n", N, 1 + 15 * N),
    ("edges_32n", N, 32 * N),
    ("spends_all", N, D_DEP + 6 * (OFFERS + T_TAR)),
    ("menu_2p30_32n", 2**30, 32 * N),
    ("menu_2p40_spends", OFFERS, D_DEP + 6 * (OFFERS + T_TAR)),
]


def setup_allowance(L, P):
    return h + 10 * L + 3 * D_DEP + P


def aux_allowance(k, L, P):
    return 2972 * N + setup_allowance(L, P) + 57 * k + 2 * (T_TAR + k) + 3 * (k + T_TAR)


def render():
    buf = StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(
        "regime L P setup_perms k Q u_perms setup_share_pct scenario "
        "front_joint_bits front_joint_norm b3_joint_bits b3_joint_norm "
        "front_joint_sha256 b3_joint_sha256".split()
    )
    for name, L, P in REGIMES:
        assert 10 * L + P <= 2**45
        st = setup_allowance(L, P)
        for k in (N, OFFERS):
            u = aux_allowance(k, L, P)
            share = f"{(100.0 * st / u):.6f}"
            for q in (2**96, 2**127):
                t = q + u
                assert t + 6 < 2**128
                _, _, work = terms(q, 0)
                a_front = work["error"]
                a_b3 = b3_privacy(q) + sum(
                    work[j] for j in ("coupling", "algebra", "birthday", "marked")
                )
                key = F(2 * (h + 5 * m) * t + 1 + k * h, c.p**6)
                nf = model.cr_bound(t + 4)
                salt = model.salt_cr_bound(t + 6)
                b_quad = min(F(1), F(t + 6, 2**128) ** 2)
                for scen, b in (("B=S", salt), ("B128^2", b_quad)):
                    j_front = a_front + key + 2 * nf + salt + 2 * b
                    j_b3 = a_b3 + key + 2 * nf + salt + 2 * b
                    if q == 2**96 and k == OFFERS:
                        cap = 659000014 if scen == "B=S" else 659000050
                        assert j_front < F(cap, 10**9 * 2**37)
                        assert j_b3 < F(cap, 10**9 * 2**37)
                        assert (j_front / q) ** 5 < F(1, 2**668)
                        assert (j_b3 / q) ** 5 < F(1, 2**668)

                    def fmt(x):
                        return c.bits(x) if x < 1 else "saturated"

                    def norm(x):
                        return c.bits(x / q) if x < 1 else "saturated"

                    out.writerow(
                        [
                            name,
                            L,
                            P,
                            st,
                            k,
                            q,
                            u,
                            share,
                            scen,
                            fmt(j_front),
                            norm(j_front),
                            fmt(j_b3),
                            norm(j_b3),
                            digest(j_front),
                            digest(j_b3),
                        ]
                    )
    return buf.getvalue().encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = HERE / "setup_grid.csv"
    data = render()
    if args.write:
        path.write_bytes(data)
    if data != path.read_bytes():
        raise SystemExit("setup_grid.csv differs")
    print(len(data.splitlines()) - 1, "rows", sha256(data).hexdigest())
