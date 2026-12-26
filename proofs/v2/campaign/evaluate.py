"""Evaluate V2.Campaign.budget with exact fractions. Only logarithms are rounded."""
import argparse
import csv
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

p, M, N, n = 2**31 - 1, 2**256, 2**21, 2**20
internal = 8 * (9*N - 3 + 2*21345 + 2*8250 + 2*3072 + 245 + 64)
assert internal == 151520064
a = F(-(-M // p**5), M)
c = a / (1-p*a)
factor = max(1, (a*p**5)**58, (c*(p**5-p))**3)
read = factor * F(659, 1000 * 2**133)
assert 1 <= factor < 1+F(1, 2**95) and read < F(7, 10 * 2**133)
# Priv/P12/Fibre.lean and P5/Rate.lean
four = (F(188190, N-20) + F(15870, p)*(a*p**5)**10*(c*p**5)**3
        + (8192+54176+99566)*c + 2*a + 3*(p*a)**16 + 3*c + F(1, 2**679))
geom = sum(four**i for i in range(8))
assert four < F(897443, 10**7)
loss = 8*(F(3, M) + F(29595, 2**496)) + 24576*F(M % p**5, M)**2


def privacy(r):
    # Priv/P14/Measure.lean, campaignBound n r 0 0
    secret = F(internal**2 + 200*(1+r+2**28*n), M)
    bad = (F((n*internal)**2 + 126*n*r, M) + 491*geom*F(n*r, M)
           + F(n*24*(3*(N//2)*r*r + (N-1)*r + N*r*n*internal + r*r*N), M*M))
    return n*(secret + loss) + bad


def poseidon(t, h):
    assert 0 <= h <= t
    if t >= p**10:
        return F(1)
    b = F(p**14, p**24-t)
    return min(F(1), (9*(t*(t-1)//2)+7*t)*b +
               h*t*(F(1, p**10-t)+F(1, p**14-t)+b))


def bits(x):
    with localcontext() as ctx:
        ctx.prec = 60
        return format(-(Decimal(x.numerator)/Decimal(x.denominator)).ln()/Decimal(2).ln(), '.9f')


def terms(Q, k, U, h):
    s = Q+1124*n
    t = U+5912*s+99014419355*k
    J = F(3*s*s+s, 2*M)
    assert J == F(s*(s-1)//2+s*(s+1), M)
    return dict(stark=s*read, birthday=J, privacy=privacy(Q), coupling=F(1369*n*s, M),
                poseidon=poseidon(t, h))


def rows(exact):
    # Cross-check against the independent P16 owner enclosure at its original r.
    assert F(620900, 10**45) < privacy(2**96 + 1369*n + 2**28*n) < F(620901, 10**45)
    for lq in (64, 96, 128):
        for lk in (0, 20, 40):
            Q, k = 2**lq, 2**lk
            assert 1369*k <= Q
            U, h = 3840*Q, n
            d = terms(Q, k, U, h)
            B = sum(d.values())
            A = B - d['poseidon']
            assert (d['birthday'] > B-d['birthday']) == (lq == 128)
            assert (B >= 1) == (lq == 128)
            cap = min(F(1), B)
            full = min(F(1), B + 1)  # Only the general probability bound on the remainder.
            d.update(extraction=A, raw=B, capped=cap, normalised=cap/Q,
                     full=full, full_normalised=full/Q)
            row = dict(logQ=lq, logk=lk, s=Q+1124*n, U=U, h=h, t=U+5912*(Q+1124*n)+99014419355*k)
            for name, x in d.items():
                row[name+'_bits'] = bits(x)
                if exact:
                    row[name+'_hex_ratio'] = f'{x.numerator:x}/{x.denominator:x}'
            row['raw_sha256'] = sha256(f'{B.numerator:x}/{B.denominator:x}'.encode()).hexdigest()
            yield row


def render(exact):
    import io
    out = io.StringIO()
    data = list(rows(exact))
    writer = csv.DictWriter(out, list(data[0]), lineterminator='\n')
    writer.writeheader()
    writer.writerows(data)
    return out.getvalue()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--exact', action='store_true', help='include reduced hexadecimal fractions')
    group.add_argument('--check', action='store_true', help='compare all digits and digests with grid.csv')
    args = parser.parse_args()
    grid = render(args.exact)
    if args.check:
        if grid != Path(__file__).with_name('grid.csv').read_text():
            raise SystemExit('grid mismatch')
        print('Verified all nine rows')
    else:
        print(grid, end='')
