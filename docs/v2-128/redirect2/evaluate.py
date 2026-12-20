"""Exact evaluation of V2.Redirect2.total. Only the displayed logarithms are rounded."""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
import io
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
prior = here.parent / 'campaign'
sys.path.insert(0, str(prior))
import evaluate as campaign  # noqa: E402

p, n = campaign.p, campaign.n


def games(t, h, m):
    one = F(1)
    if t >= p**10:
        return one, one, one
    b = F(p**14, p**24 - t)
    pairs = t * (t - 1) // 2
    nullifier = min(one, (2*pairs + t)*b)
    assert nullifier == min(one, t*t*b)
    all_cr = (9*pairs + 7*t)*b
    if h + 2*m > t:
        return one, nullifier, all_cr
    owner = t*(F(h, p**10-t) + F(h+m, p**14-t) +
               F(2*m, p**24-t-h-2*m) + (h+m)*b)
    assert min(one, all_cr + t*h*(F(1, p**10-t) + F(1, p**14-t) + b)) == campaign.poseidon(t, h)
    return min(one, owner), nullifier, all_cr


def rows(exact):
    with (here.parent / 'redirect/grid.csv').open() as f:
        old = list(csv.DictReader(f))
    assert len(old) == 9
    for base, previous in zip(campaign.rows(False), old, strict=True):
        lq, lk = base['logQ'], base['logk']
        Q, k, h, m, U = 2**lq, 2**lk, n, n, 3840*2**lq
        assert (lq, lk) == (int(previous['logQ']), int(previous['logk']))
        t = U + 5912*(Q + 1124*n) + 99014419355*k
        assert 1369*k <= Q and t == base['t'] and h + 2*m <= t < p**10
        parts = campaign.terms(Q, k, U, h)
        A = sum(parts[j] for j in ('privacy', 'coupling', 'stark', 'birthday'))
        owner, cr, all_cr = games(t, h, m)
        W = min(F(1), owner + cr)
        conservative = min(F(1), owner + all_cr)
        raw = A + W
        full = min(F(1), raw)
        assert 0 < owner < W <= conservative < 1
        assert (A >= 1) == (full == 1) == (lq == 128)
        if lq == 96:
            assert owner < F(1, 2**179) and W < F(1, 2**91) and full < F(1, 2**37)
            assert campaign.bits(owner)[:9] == '179.16355'
            assert campaign.bits(conservative)[:8] == '89.32711'
        row = dict(logQ=lq, logk=lk, n=n, h=h, m=m, U=U, t=t)
        for name, val in dict(privacy=parts['privacy'], A=A, owner=owner, nfCR=cr, W=W,
                              owner_allCR=conservative, raw=raw, full=full, normalised=full/Q).items():
            ratio = f'{val.numerator:x}/{val.denominator:x}'
            row[name+'_bits'] = campaign.bits(val)
            if name in ('A', 'W', 'raw', 'full'):
                row[name+'_sha256'] = sha256(ratio.encode()).hexdigest()
            if exact:
                row[name+'_hex_ratio'] = ratio
        assert row['A_sha256'] == previous['A_sha256']
        yield row


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--exact', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    assert games(p**10, n, n) == (1, 1, 1)
    assert games(n, n, n)[0] == 1
    data = list(rows(args.exact))
    buf = io.StringIO()
    writer = csv.DictWriter(buf, list(data[0]), lineterminator='\n')
    writer.writeheader()
    writer.writerows(data)
    if args.check:
        if buf.getvalue() != (here/'grid.csv').read_text():
            raise SystemExit('Redirect grid mismatch')
        print('Verified nine exact bounds and the prior extraction digests')
    else:
        print(buf.getvalue(), end='')
