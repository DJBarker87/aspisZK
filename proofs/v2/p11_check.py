"""Recompute the campaign numbers and validate the focused P11 receipts."""
import csv
from fractions import Fraction
from hashlib import sha256
import json
from math import log2
from pathlib import Path
import re
from statistics import median

here = Path(__file__).resolve().parent
repo = here.parents[1]
U, f = 2**256, (2**31-1)**5
B = 8*(9*2**21-3 + 2*21345 + 2*8250 + 2*3072 + 245 + 64)
L = 8*(Fraction(3,U)+Fraction(29595,2**496)) + 24576*Fraction(U%f,U)**2
a = Fraction((U+f-1)//f,U)


def total(n, extra=0):
    r = 2**96 + 1369*2**20 + 2**28*(2**20+n)
    return min(1,n*(Fraction(B*B+200*(1+r),U)+L+extra))


def measurements(old):
    label = 'old' if old else 'new'
    data = [json.loads(v) for v in (here/'p11-evidence'/(label+'.jsonl')).read_text().splitlines()]
    assert len(data) == (16 if old else 64)
    for k,x in enumerate(data):
        assert x['kind'] == ('transfer' if k%2 else 'withdrawal')
        assert x['verified'] and x['proof_bytes'] == 65372 and x['threads'] == 3
        assert x['ranks'] == ([509,510,510] if old else [319,320,510,510])
    assert len({x['sha256'] for x in data}) == len(data)
    count = sum(1+x['attempt'] for x in data)
    assert count == len(data)
    times = [x['wall_ms'] for x in data]
    print(label, len(data), 'published from', count, 'attempts, medians (ms)',
          median(times[:16]),median(times))
    return median(times[:16])


def receipts():
    rows = list(csv.DictReader((here/'lean/P11-receipts.tsv').open(),delimiter='\t'))
    assert len(rows) == 276 and len({row['target'] for row in rows}) == len(rows)
    for row in rows:
        assert row['exit'] == row['swaps'] == '0'
        assert sha256((repo/row['target']).read_bytes()).hexdigest() == row['sha256']
    audit = (here/'lean/P11-statements.txt').read_text()
    names = re.findall("^'([^']+)' (?:depends on axioms: .*|does not depend on any axioms)$",audit,re.M)
    assert len(names) == len(set(names)) == 360
    assert names == re.findall('^#print axioms (.*)$',(here/'lean/P11/Audit.lean').read_text(),re.M)
    used = {a for xs in re.findall(r'depends on axioms: \[(.*?)\]',audit) for a in xs.split(', ')}
    assert used == {'propext','Classical.choice','Quot.sound'}
    print(len(rows),'source digests,',len(names),'declarations,',sorted(used))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    n = 2**20
    assert B == 151520064
    assert total(21474836) < Fraction(1,2**128) < total(21474837)
    assert total(61504,2176*a) < Fraction(1,2**128) < total(61505,2176*a)
    x = total(n)
    src = (here/'lean/P11/Numerics.lean').read_text()
    assert str(x.numerator) in src and str(x.denominator) in src
    print('exact',x)
    print('bits before, after, sampling only',*(-log2(v) for v in (total(n,2176*a),x,n*L)))
    before,after = measurements(True),measurements(False)
    print('median change (%)',100*(after/before-1))
    receipts()
