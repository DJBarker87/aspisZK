"""Exact PIN-3 campaign terms. Only the base-two logarithms are rounded."""
import argparse
import csv
import importlib.util
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys

from fixture import load

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from model import evaluate as model

if not __debug__:
    raise RuntimeError("Enable assertions")
spec = importlib.util.spec_from_file_location('pin3', ROOT.parent/'lean436/Pin3/campaign.py')
pin3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pin3)
c = model.campaign
M, N, n = c.M, c.N, c.n
k = h = m = n
internal = 151388064 + 16*8246
assert internal == 151520000


def terms(q, extra):
    """Return uncapped components for arbitrary non-negative integer budgets."""
    assert q >= 0 and extra >= 0
    s = q + 1124*n
    t = q + extra + 5912*s + 99014419355*k
    privacy = dict(
        secret=F(n*(internal**2 + 200*(1+q+2**28*n)), M),
        draws=n*(8*(F(3,M)+F(29591,2**496)) + 24576*F(M % c.p**5,M)**2),
        private_pairs=F((n*internal)**2, M),
        public_hits=F(126*n*q, M),
        retries=491*c.geom*F(n*q, M),
        half=F(n*24*(N//2)*q*q, M*M),
        two_halves=F(2*n*24*(N//2)*q*q, M*M),
        parent=F(n*24*(N-1)*q, M*M),
        private_cross=F(n*24*N*q*n*internal, M*M),
        square=F(n*24*N*q*q, M*M),
    )
    overhead = dict(
        privacy=sum(privacy.values()),
        coupling=F(1369*n*s, M),
        algebra=s*c.read,
        birthday=F(s*(s-1)//2, M),
        marked=F(s*(s+1), M),
    )
    assert overhead['privacy'] == pin3.campaign(8246,n,q,0,0)
    assert overhead['birthday'] + overhead['marked'] == F(3*s*s+s, 2*M)
    games = dict(owner=model.owner_bound(t,h,m), nf=model.cr_bound(t), salt=model.salt_cr_bound(t))
    error = sum(overhead.values())
    each = min(F(1), F(t, 2**128))
    joint = error + 3*each
    capacity = error + sum(games.values())
    return s, t, dict(**privacy, **overhead, error=error, each128=each, joint=joint,
                      **games, capacity=capacity)


def digest(x):
    return sha256(f'{x.numerator:x}/{x.denominator:x}'.encode()).hexdigest()


def direct(q, aux, error):
    base = q + h + 2*m + 4 + aux
    scan = 4*k*m + 4
    owner_salt = min(F(1), F(base, 2**128))
    nf = min(F(1), F(base+scan, 2**128))
    return dict(direct_owner=owner_salt, direct_salt=owner_salt, direct_nf=nf,
                direct=error + 2*owner_salt + nf)


def row(lg):
    q = 1 << lg
    # Reproduce the previous illustrative outside allowance including q.
    extra = 3839*q
    s,t,d = terms(q,extra)
    d.update(direct(q, q, d["error"]))
    if lg == 96:
        assert sha256(str(d['privacy']).encode()).hexdigest() == '9c7153d9edce95121852f33e6974fe5edb37685f4401a7970f98fa87207448a7'
        assert F(1,2**38) < d['error'] < F(1,2**37)
        assert F(1,2**30) < d['direct'] < F(1,2**29)
        assert F(1,2**18) < d['joint'] < F(1,2**17)
    out = dict(logQ=lg, n=n, k=k, h=h, m=m, extra=extra, s=s, t=t, direct_extra=q+h+2*m+4)
    for key, x in d.items():
        out[key+'_bits'] = c.bits(x)
        if key in ('error','joint','capacity','direct'):
            cap = min(F(1), x)
            out[key+'_capped_bits'] = c.bits(cap)
            out[key+'_normalised_bits'] = c.bits(cap/q)
            out[key+'_sha256'] = digest(x)
    return out


def fixture():
    _,keys,_ = load()
    def counts(xs):
        return len(xs), sum(len(x) for x in xs), sum((len(x)+8)//64+1 for x in xs)
    assert counts(keys[:190]) == (190,22098,438)
    assert counts(keys[190:]) == (1097,87858,2425)
    assert counts(keys) == (1287,109956,2863)
    print('Withdrawal verifier requests, bytes and padded blocks', counts(keys))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--check', action='store_true')
    group.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100000)
    fixture()
    assert terms(0,0)[2]['error'] > 0
    grid = [row(lg) for lg in (0,20,32,48,64,80,96,104,108,112,113,114,115,116,120,122,123,124,125,126,127,128)]
    assert grid[-1]['error_capped_bits'] == '0.000000000'
    buf = StringIO()
    writer = csv.DictWriter(buf, list(grid[0]), lineterminator='\n')
    writer.writeheader()
    writer.writerows(grid)
    path = ROOT/'work.csv'
    if args.write:
        path.write_text(buf.getvalue())
    assert path.read_bytes() == buf.getvalue().encode()
    print(len(grid), 'rows', sha256(path.read_bytes()).hexdigest())
