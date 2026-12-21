"""Exact rational bounds for D1Route, D1, and PIN-3 at uDerived = 3,229,614,080 (< 2^31.59)."""
import argparse
import csv
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'model4'))
from work_grid import terms, c, n, model, digest

if not __debug__:
    raise RuntimeError('Enable assertions')

assert n == 2**20 and c.p == 2**31 - 1
H = K = M = n
D_MAX = 8 * n
T_MAX = 3 * n

# Derived primitive-call components outside caller Q (REFEREE-REDIRECT3 item 3)
U_SIM = 2972 * n                 # 3,116,367,872
U_BATCH = 57 * K                 # 59,768,832
U_SETUP = 3 * D_MAX + H + 6 * n  # 32,505,856
U_SALT = 0                       # 0
U_NF = 2 * (T_MAX + K)           # 8,388,608
U_OPEN = 3 * (K + T_MAX)         # 12,582,912
U_DERIVED = U_SIM + U_BATCH + U_SETUP + U_SALT + U_NF + U_OPEN

assert U_DERIVED == 3_229_614_080 == 3080 * n == 385 * 2**23
assert U_OPEN == 12_582_912 == 3 * 2**22
assert 2**146 < 385**17 and 385**39 < 2**335 and 385**10 < 2**86


def row(q, u, label, h, m, k, rows, words, check):
    t = q + u
    assert rows <= t and t + 6 < 2**128
    _, _, original = terms(q, 0)
    recovery = original['error']
    exclusions = 2 * rows * (t - rows) + 2 * rows**2 + 1
    assert exclusions == 2 * rows * t + 1
    key = Fraction(exclusions + k * h, c.p**words)
    nullifier = model.cr_bound(t + 4)
    salt = model.salt_cr_bound(t + check)
    # Illustrative commitment binding curve B = S; the theorem is polymorphic in B.
    binding = model.salt_cr_bound(t + 6)
    redirect = min(Fraction(1), recovery + key + nullifier + salt)
    joint = min(Fraction(1), redirect + binding)
    return dict(
        profile=label,
        Q=q,
        u=u,
        t=t,
        h=h,
        m=m,
        k=k,
        private_rows=rows,
        n=n,
        recovery_bits=c.bits(recovery),
        key_uncapped_bits=c.bits(key),
        nullifier_bits=c.bits(nullifier),
        salt_bits=c.bits(salt),
        illustrative_binding_bits=c.bits(binding),
        redirect_bits=c.bits(redirect),
        joint_bits=c.bits(joint),
        normalised_bits=c.bits(joint / q) if q and joint < 1 else '',
        joint_sha256=digest(joint),
    )


def build_rows():
    out = []
    # Main derived-budget grid (u = 3,229,614,080)
    qs = (0, 1, 2**64, 2**96, 2**101, 2**102, 2**120, 2**127, 2**128 - U_DERIVED - 7)
    for q in qs:
        out.append(row(q, U_DERIVED, 'D1-derived', H, M, K, H + 5 * M, 6, 6))
        out.append(row(q, U_DERIVED, 'PIN3-derived', H, H, K, 3 * H, 4, 4))
    # Two-spend single-account pair at Q = 2^64, 2^96, 2^127 (d = 1 + 5*2 = 11, h = 1, k = 2)
    for q in (2**64, 2**96, 2**127):
        out.append(row(q, U_DERIVED, 'D1-pair-derived', 1, 2, 2, 11, 6, 6))
    # Comparison rows at legacy illustrative u = 2^64
    for q in (2**64, 2**96, 2**127):
        out.append(row(q, 2**64, 'D1-u64', H, M, K, H + 5 * M, 6, 6))
        out.append(row(q, 2**64, 'PIN3-u64', H, H, K, 3 * H, 4, 4))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(100000)
    rows = build_rows()
    buf = StringIO()
    writer = csv.DictWriter(buf, rows[0].keys(), lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    target = ROOT / 'budget_grid.csv'
    if args.write:
        target.write_text(buf.getvalue())
    assert target.read_bytes() == buf.getvalue().encode()
    print(len(rows), 'cases', sha256(target.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
