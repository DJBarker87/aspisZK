"""Exact probabilities for the two ideal games. Only logarithms are rounded."""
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
assert n == 2**20 and c.p == 2**31-1
h = k = n
u = 2**64


def row(q, label, rows, words, check):
    t = q + u
    assert rows <= t and t + 6 < 2**128
    _, _, original = terms(q, 0)
    recovery = original['error']
    exclusions = 2 * rows * (t - rows) + 2 * rows**2 + 1
    assert exclusions == 2 * rows * t + 1
    key = Fraction(exclusions + h*k, c.p**words)
    nullifier = model.cr_bound(t + 4)
    salt = model.salt_cr_bound(t + check)
    # For this illustration only, assign the nested commitment game the
    # same capacity curve as the salt game. The theorem takes any curve.
    binding = model.salt_cr_bound(t + 6)
    redirect = min(Fraction(1), recovery + key + nullifier + salt)
    joint = min(Fraction(1), redirect + binding)
    if q == 2**96:
        lo = 5 if label == 'PIN-3' else 37
        assert Fraction(1, 2**(lo+1)) < joint < Fraction(1, 2**lo)
    return dict(profile=label, Q=q, u=u, t=t, private_rows=rows, n=n, h=h, k=k,
                recovery_bits=c.bits(recovery), key_uncapped_bits=c.bits(key),
                nullifier_bits=c.bits(nullifier), salt_bits=c.bits(salt),
                illustrative_binding_bits=c.bits(binding), redirect_bits=c.bits(redirect),
                joint_bits=c.bits(joint),
                normalised_bits=c.bits(joint/q) if q and joint < 1 else '',
                joint_sha256=digest(joint))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(100000)
    rows = [row(q, *profile)
            for q in (0, 1, 2**64, 2**96, 2**101, 2**102, 2**120, 2**127, 2**128-u-7)
            for profile in [('PIN-3', 3*h, 4, 4), ('D1', 6*h, 6, 6)]]
    buf = StringIO()
    writer = csv.DictWriter(buf, rows[0].keys(), lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    target = ROOT / 'grid.csv'
    if args.write:
        target.write_text(buf.getvalue())
    assert target.read_bytes() == buf.getvalue().encode()
    print(len(rows), 'cases', sha256(target.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
