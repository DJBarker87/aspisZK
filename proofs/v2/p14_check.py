"""Check the P14 numerical record, declaration coverage, and single-file receipts."""
import csv
import re
import sys
from fractions import Fraction as Q
from hashlib import sha256
from math import log2
from pathlib import Path

sys.set_int_max_str_digits(0)

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / 'lean'
ALLOWED = {'Classical.choice', 'Quot.sound', 'propext'}


def numbers():
    n = k = p = 2**20
    q, u, b, m, N = 2**96, 2**256, 2**31 - 1, 151520064, 2**21
    f = b**5
    target = Q(1, 2**128)
    dy130 = Q(1, 2**130)
    dy131 = Q(1, 2**131)

    atom = Q(-(-u // f), u)
    accepted = atom / (1 - b * atom)
    density = (f * atom) ** 10 * (f * accepted) ** 3
    guard = (
        Q(188190, 2**21 - 20)
        + Q(15870, b) * density
        + (8192 + 54176 + 99566) * accepted
        + 2 * atom
        + 3 * (b * atom) ** 16
        + 3 * accepted
        + Q(1, 2**679)
    )
    geom = sum(guard**i for i in range(8))

    loss = 8 * (Q(3, u) + Q(29595, 2**496)) + 24576 * Q(u % f, u) ** 2
    limit = lambda j, kk, pp: q + 1369 * kk + 2**28 * (pp + j)
    ext_r = lambda kk, pp: q + 1369 * kk + 2**28 * pp
    private = lambda j, kk, pp: Q(m * m + 200 * (1 + limit(j, kk, pp)), u)

    def parts(j, kk, pp):
        r = ext_r(kk, pp)
        c_term = j * private(j, kk, pp)
        l_term = j * loss
        b1 = Q((j * m) ** 2, u)
        b2 = Q(126 * j * r, u)
        b3 = 491 * geom * Q(j * r, u)
        b4a = Q(j * 24 * (N // 2) * r * r, u * u)
        b4b = Q(2 * j * 24 * (N // 2) * r * r, u * u)
        b4c = Q(j * 24 * (N - 1) * r, u * u)
        b4d = Q(j * 24 * N * r * (j * m), u * u)
        b4e = Q(r * r * j * 24 * N, u * u)
        bad = b1 + b2 + b3 + b4a + b4b + b4c + b4d + b4e
        return {
            'nC': c_term,
            'nL': l_term,
            'subtotal': c_term + l_term,
            'B1': b1,
            'B2': b2,
            'B3': b3,
            'B4a': b4a,
            'B4b': b4b,
            'B4c': b4c,
            'B4d': b4d,
            'B4e': b4e,
            'badBound': bad,
            'campaignBound': c_term + l_term + bad,
        }

    owner = parts(n, k, p)
    cb = lambda j, kk, pp: parts(j, kk, pp)['campaignBound']

    assert Q(620900, 10**45) < owner['campaignBound'] < Q(620901, 10**45)
    assert dy131 < owner['campaignBound'] < dy130 < target
    assert cb(4962934, k, p) < target < cb(4962935, k, p)
    assert cb(4962934, 4962934, 4962934) < target < cb(4962935, 4962935, 4962935)

    lower_hit = lambda j: Q(1414106 * j, 2**160)
    assert lower_hit(3037) <= target < lower_hit(3038)
    assert lower_hit(n) > 345 * target

    lines = [
        f'n = k = p = {n}, q = {q}, r = {ext_r(k, p)}, limit = {limit(n, k, p)}',
        'Exact fractions followed by rounded decimals and negative binary logarithms.',
    ]
    for name, value in [
        ('target (2^-128)', target),
        ('nC (private derivation, 200 seed groups)', owner['nC']),
        ('nL (private sampling floor)', owner['nL']),
        ('P11/P12 subtotal n(C+L)', owner['subtotal']),
        ('B1 (internal tape collisions)', owner['B1']),
        ('B2 (frontier-leaf queries, 126 per payment)', owner['B2']),
        ('B3 (live transcript-key queries, 491 * geom)', owner['B3']),
        ('B4a (both sibling deep leaves hit)', owner['B4a']),
        ('B4b (deep leaf hit + sibling in branch query)', owner['B4b']),
        ('B4c (direct internal branch query)', owner['B4c']),
        ('B4d (fresh deep-leaf answer = payment word)', owner['B4d']),
        ('B4e (fresh deep-leaf answer = later ask answer)', owner['B4e']),
        ('badBound (sum of B1..B4e)', owner['badBound']),
        ('campaignBound at n = k = p = 2^20, q = 2^96', owner['campaignBound']),
        ('campaignBound at n = 4962934 (fixed k=p=2^20)', cb(4962934, k, p)),
        ('campaignBound at n = 4962935 (fixed k=p=2^20)', cb(4962935, k, p)),
        ('campaignBound at n = k = p = 4962934 (diagonal)', cb(4962934, 4962934, 4962934)),
        ('campaignBound at n = k = p = 4962935 (diagonal)', cb(4962935, 4962935, 4962935)),
        ('Trial.Four.cost (one-attempt guard failure)', guard),
        ('geom sum_{i=0}^7 (Trial.Four.cost)^i', geom),
        ('lowerHit at n = 2^20 (padding-leaf hit rate)', lower_hit(n)),
        ('lowerHit at n = 3037', lower_hit(3037)),
        ('lowerHit at n = 3038', lower_hit(3038)),
    ]:
        lines.extend([
            f'{name} = {value}',
            f'    {float(value):.16e}   {-log2(value):.12f}',
        ])
    lines.append(f'target / campaignBound(2^20) = {float(target / owner["campaignBound"]):.12f}')
    return '\n'.join(lines) + '\n'


def audit():
    src = (LEAN / 'P14/Audit.lean').read_text()
    out = (LEAN / 'P14-statements.txt').read_text()
    checked = re.findall(r'^#check @(\S+)', src, re.M)
    printed = re.findall(r'^#print axioms (\S+)', src, re.M)
    records = re.findall(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out
    )
    assert not any(x in out for x in ('warning:', 'error:', 'sorryAx', 'ofReduceBool', 'trustCompiler'))
    assert len(set(checked)) == len(records) == 453
    assert checked == printed == [name for name, _ in records]
    used = {name: set(re.findall(r'[\w.]+', items)) for name, items in records}
    assert set().union(*used.values()) == ALLOWED
    result = {}
    for path in sorted((LEAN / 'P14').glob('*.lean')):
        source = path.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source)
        if path.stem == 'Audit':
            result[path.name] = ','.join(sorted(ALLOWED))
            continue
        ns_stack = []
        names = []
        for line in source.splitlines():
            m_ns = re.match(r'^namespace (\S+)', line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
            m_end = re.match(r'^end (\S+)', line)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
            m_d = re.match(r'^(?:theorem|lemma|def|abbrev|structure|inductive) (\S+)', line)
            if m_d:
                names.append('.'.join(ns_stack) + '.' + m_d.group(1))
        axioms = set().union(*(used.pop(name) for name in names))
        result[path.name] = ','.join(sorted(axioms)) or 'none'
    assert not used
    return result


def verify():
    by_file = audit()
    with (LEAN / 'P14-receipts.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    for row in rows:
        path = ROOT / row['target'].removeprefix('docs/v2-128/')
        assert path.parent == LEAN / 'P14'
        assert sha256(path.read_bytes()).hexdigest() == row['sha256']
        assert re.fullmatch('[0-9a-f]{40}', row['source_revision'])
        assert row['exit'] == row['swaps'] == '0'
        assert row['axioms'] == by_file.pop(path.name)
        assert float(row['wall_s']) > 0 and 0 < int(row['peak_rss_bytes']) < 8 * 2**30
    assert not by_file
    assert (LEAN / 'P14-numbers.txt').read_text() == numbers()
    print(
        f"453 declarations, {len(rows)} Lean targets, "
        f"{sum(float(r['wall_s']) for r in rows):.2f} s, "
        f"{max(int(r['peak_rss_bytes']) for r in rows)} bytes peak RSS"
    )
    print('Axiom lists, source hashes, receipts and exact fractions verified.')


if __name__ == '__main__':
    verify()
