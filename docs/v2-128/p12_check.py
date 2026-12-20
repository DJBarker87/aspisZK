"""Recompute the campaign allowance and the independent-pool guard bound."""
from fractions import Fraction as Q
from hashlib import sha256
from math import log2
from pathlib import Path
import csv
import re


def calculate():
    n = k = p = 2**20
    q = 2**96
    b, f, u = 2**31 - 1, (2**31 - 1)**5, 2**256
    slots = 151520064
    external = q + 1369*k + 2**28*p
    limit = external + 2**28*n
    private = Q(slots**2 + 200*(1 + limit), u)
    loss = 8*(Q(3, u) + Q(29595, 2**496)) + 24576*Q(u % f, u)**2
    subtotal = n*(private + loss)
    residual = Q(1, 2**128) - subtotal
    source = (Path(__file__).parent / 'lean/P11/Numerics.lean').read_text()
    match = re.search(r'theorem evaluation.*?=\s*(\d+) /\s*\((\d+) :', source, re.S)
    assert subtotal == Q(int(match[1]), int(match[2]))
    assert Q(1, 2**129) < residual < Q(1, 2**128)
    print(f'external = {external}\nlimit = {limit}')
    for label, value in [('nC', n*private), ('nL', n*loss), ('subtotal', subtotal),
                         ('residual', residual), ('residual/n', residual/n)]:
        print(f'{label} = {value}\n    {float(value):.15e}   {-log2(value):.12f} bits')
    atom = Q(-(-u//f), u)
    accepted = atom/(1-b*atom)
    degree = 8*1024 + 319*6 + 28*3195
    nodes = 106845 + 319*255
    assert (degree, nodes) == (99566, 188190)
    density = (atom*f)**10 * (accepted*f)**3
    cost = (Q(nodes, 2**21-20) + Q(15870, b)*density +
            (8192+54176+degree)*accepted + 2*atom +
            3*(b*atom)**16 + 3*accepted + Q(1, 2**679))
    upper = Q(897443, 10**7)
    assert cost < upper
    assert loss < Q(1, 2**200)
    assert upper**8 + 8*Q(1, 2**70) + Q(1, 2**200) < Q(4208, 10**12)
    print(f'guard failure bound = {float(cost):.15e}')
    print(f'guard publication lower bound = {float(1-cost):.15e}')


def audit(root):
    source = (root/'lean/P12/Audit.lean').read_text()
    log = (root/'lean/P12-statements.txt').read_text()
    checked = re.findall(r'^#check @(\S+)', source, re.M)
    printed = re.findall(r'^#print axioms (\S+)', source, re.M)
    records = re.findall(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    assert len(set(checked)) == len(records) == 558
    assert checked == printed == [name for name, _ in records]
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    axioms = {name: set(a.replace(' ', '').split(',')) - {''} for name, a in records}
    assert set().union(*axioms.values()) == allowed
    assert not any(s in log for s in ('warning:', 'error:', 'sorryAx'))
    print(f"{len(checked)} declarations, {sum(not x for x in axioms.values())} axiom-free")
    by_file = {}
    for path in (root/'lean/P12').glob('*.lean'):
        if path.name == 'Audit.lean':
            continue
        text = path.read_text()
        ns = re.search(r'^namespace (\S+)', text, re.M)[1]
        names = re.findall(r'^(?:theorem|def|structure|inductive|abbrev) (\S+)', text, re.M)
        used = set().union(*(axioms.pop(f'{ns}.{name}') for name in names))
        by_file[path.name] = ','.join(sorted(used)) or 'none'
    assert not axioms
    return by_file


def verify():
    root = Path(__file__).resolve().parent
    by_file = audit(root)
    with (root/'lean/P12-imports.tsv').open() as file:
        imports = list(csv.DictReader(file, delimiter='\t'))
    for row in imports:
        path = root/row['target'].removeprefix('docs/v2-128/')
        assert sha256(path.read_bytes()).hexdigest() == row['sha256']
        assert row['exit'] == row['swaps'] == '0'
    print(f"{len(imports)} imported targets, {sum(float(r['wall_s']) for r in imports):.2f} s, "
          f"{max(int(r['peak_rss_bytes']) for r in imports)} bytes peak RSS")
    receipt = root/'lean/P12-receipts.tsv'
    with receipt.open() as file:
        rows = list(csv.DictReader(file, delimiter='\t'))
    files = set((root/'lean/P12').glob('*.lean'))
    for row in rows:
        path = root/row['target'].removeprefix('docs/v2-128/')
        assert sha256(path.read_bytes()).hexdigest() == row['sha256']
        assert row['exit'] == '0'
        assert row['swaps'] == '0'
        assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', path.read_text())
        if path.name != 'Audit.lean':
            assert row['axioms'] == by_file[path.name]
        files.remove(path)
    assert not files
    print(f"{len(rows)} Lean targets, {sum(float(r['wall_s']) for r in rows):.2f} s, "
          f"{max(int(r['peak_rss_bytes']) for r in rows)} bytes peak RSS")


if __name__ == '__main__':
    calculate()
    verify()
