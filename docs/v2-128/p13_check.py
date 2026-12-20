"""Check the P13 numerical record, declaration coverage and single-file receipts."""
import csv
import re
from fractions import Fraction as Q
from hashlib import sha256
from math import log2
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / 'lean'
ALLOWED = {'Classical.choice', 'Quot.sound', 'propext'}


def numbers():
    n = k = p = 2**20
    q, u, b, m = 2**96, 2**256, 2**31-1, 151520064
    f = b**5
    target = Q(1, 2**128)
    limit = lambda j: q + 1369*k + 2**28*(p+j)
    private = lambda r: Q(m*m + 200*(1+r), u)
    loss = 8*(Q(3, u) + Q(29595, 2**496)) + 24576*Q(u % f, u)**2
    subtotal = lambda j: min(1, j*(private(limit(j)) + loss))
    residual = target - subtotal(n)
    numeral = (LEAN/'P11/Numerics.lean').read_text()
    a, d = re.search(r'theorem evaluation.*?=\s*(\d+) /\s*\((\d+) :', numeral, re.S).groups()
    assert subtotal(n) == Q(int(a), int(d))
    assert subtotal(21474836) < target < subtotal(21474837)
    assert limit(n) < 2**97 and target/2 < residual < target
    disclosed = 1 + 245 + 3*21*22
    hidden = 3*2**19 - disclosed
    assert m*(m*2**96 + 2**50) <= 2**154
    assert Q(91, 100) - Q(2**154, u) > Q(9, 10)
    charge = int(Q(9, 10)*hidden/2)
    assert charge == 707054
    lower = lambda j: Q(charge*j, 2**160)
    combined = lambda j: min(1, subtotal(j) + lower(j))
    assert combined(6072) < target < combined(6073)
    assert lower(n) > 172*target
    atom = Q(-(-u//f), u)
    accepted = atom/(1-b*atom)
    density = (f*atom)**10 * (f*accepted)**3
    guard = (Q(188190, 2**21-20) + Q(15870, b)*density
             + (8192+54176+99566)*accepted + 2*atom
             + 3*(b*atom)**16 + 3*accepted + Q(1, 2**679))
    fee = lambda s: Q(m*(m+6*s), u)
    single = private(2**28) + fee(0) + loss
    assert guard < Q(8974429, 10**8)
    assert single <= Q(1, 2**200) and fee(2**97) <= target/2
    assert 1-guard-max(single, fee(2**97)+loss) > Q(9102557, 10**7)
    lines = [f'n = k = p = {n}, q = {q}, limit = {limit(n)}',
             'Exact fractions followed by rounded decimals and negative binary logarithms.']
    for name, value in [
        ('target', target), ('nC', n*private(limit(n))), ('nL', n*loss),
        ('subtotal', subtotal(n)), ('residual', residual), ('residual/n', residual/n),
        ('exposure lower bound for the constant client', lower(n)),
        ('lower bound on the P12 expression', combined(n)),
        ('lower expression at 6072', combined(6072)),
        ('lower expression at 6073', combined(6073)),
        ('subtotal at 21474836', subtotal(21474836)),
        ('subtotal at 21474837', subtotal(21474837)),
        ('guard failure upper bound', guard), ('freshness cost at zero', fee(0)),
        ('freshness cost at 2^97', fee(2**97)), ('single real payment error', single),
        ('single real first publication lower bound', 1-guard-single),
        ('fresh replay first publication lower bound at 2^97', 1-guard-fee(2**97)-loss)]:
        lines.extend([f'{name} = {value}', f'    {float(value):.16e}   {-log2(value):.12f}'])
    lines.extend([f'exposure lower bound / residual = {float(lower(n)/residual):.12f}',
                  'The negative logarithms of lower bounds are not security guarantees.',
                  'Full campaign advantage and largest secure n remain unknown.'])
    return '\n'.join(lines) + '\n'


def audit():
    src = (LEAN/'P13/Audit.lean').read_text()
    out = (LEAN/'P13-statements.txt').read_text()
    checked = re.findall(r'^#check @(\S+)', src, re.M)
    printed = re.findall(r'^#print axioms (\S+)', src, re.M)
    records = re.findall(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out)
    assert not any(x in out for x in ('warning:', 'error:', 'sorryAx'))
    assert len(set(checked)) == len(records) == 235
    assert checked == printed == [name for name, _ in records]
    used = {name: set(re.findall(r'[\w.]+', items)) for name, items in records}
    assert set().union(*used.values()) == ALLOWED
    result = {}
    for path in sorted((LEAN/'P13').glob('*.lean')):
        source = path.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source)
        names = []
        for line in source.splitlines():
            if line.startswith('namespace '):
                ns = line.split()[1]
                if ns == 'TrialHash':
                    ns = 'V2.ZK.Campaign.Seeded.Online.Wire.TrialHash'
            m = re.match(r'^(?:theorem|lemma|def|abbrev|structure|inductive) (\S+)', line)
            if m:
                names.append(ns + '.' + m[1])
        axioms = set().union(*(used.pop(name) for name in names))
        if path.stem == 'Audit':
            axioms = ALLOWED
        result[path.name] = ','.join(sorted(axioms)) or 'none'
    assert not used
    return result


def verify():
    by_file = audit()
    with (LEAN/'P13-receipts.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    for row in rows:
        path = ROOT / row['target'].removeprefix('docs/v2-128/')
        assert path.parent == LEAN/'P13'
        assert sha256(path.read_bytes()).hexdigest() == row['sha256']
        assert re.fullmatch('[0-9a-f]{40}', row['source_revision'])
        assert row['exit'] == row['swaps'] == '0'
        assert row['axioms'] == by_file.pop(path.name)
        assert float(row['wall_s']) > 0 and 0 < int(row['peak_rss_bytes']) < 8*2**30
    assert not by_file
    assert (LEAN/'P13-numbers.txt').read_text() == numbers()
    print(f"235 declarations, {len(rows)} Lean targets, "
          f"{sum(float(r['wall_s']) for r in rows):.2f} s, "
          f"{max(int(r['peak_rss_bytes']) for r in rows)} bytes peak RSS")
    print('Axiom lists, source hashes, receipts and exact fractions verified.')


if __name__ == '__main__':
    verify()
