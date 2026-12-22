"""Check focused Lean receipts against the staged sources and axiom reports."""
from hashlib import sha256
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("run without -O")

runs = ['target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256']
audit = ['target\tdeclaration\taxioms']
seen = set()
for name in sys.argv[1:]:
    raw = Path('src', name+'.lean').read_bytes()
    log = Path('logs', name+'.log').read_text()
    row = Path('logs', name+'.time').read_text().strip()
    target, code, wall, rss, swap, digest = row.split('\t')
    assert target == name and digest == sha256(raw).hexdigest(), name
    assert code == swap == '0' and int(rss) < 8*1024*1024 and float(wall) > 0
    assert not re.search('sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler', log)
    runs.append(row)
    lines = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    prints = re.findall(r'^#print axioms (\S+)', raw.decode(), re.M)
    assert len(lines) == len(prints), name
    for (decl, axioms), cmd in zip(lines, prints):
        assert decl == cmd or decl.endswith('.'+cmd), (decl, cmd)
        seen.add(decl)
        audit.append(f'{name}\t{decl}\t{" ".join(axioms.split())}')
assert {'V2.Coupling.Thirteen.issued','V2.Coupling.Thirteen.observed',
        'V2.Coupling.Universal.rawWord','V2.Coupling.History.counted',
        'V2.Coupling.Thirteen.publication','V2.Prover13.Back.writes'} <= seen
for name, rows in [('runs',runs), ('axioms',audit)]:
    text = '\n'.join(rows)+'\n'
    assert '/home/' not in text and '/Users/' not in text
    Path(name+'.tsv').write_text(text)
    print(name,len(rows)-1)
