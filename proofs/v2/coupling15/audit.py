"""Collect source-specific Lean timing and axiom records from a focused run."""
from pathlib import Path
from hashlib import sha256
import re

if not __debug__:
    raise RuntimeError("run without -O")
runs = ['target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256']
audit = ['target\tdeclaration\taxioms']
seen = set()
for p in map(Path,['bal','join']):
    for name in (p/'targets').read_text().split():
        f = p/'src'/(name+'.lean')
        raw = f.read_bytes()
        log = (p/'logs'/(name+'.log')).read_text()
        t = (p/'logs'/(name+'.time')).read_text().strip()
        target,code,wall,rss,swap,digest = t.split('\t')
        assert target == name and digest == sha256(raw).hexdigest(),name
        assert code == swap == '0' and int(rss) < 8*1024*1024
        assert not re.search('sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler',log)
        runs.append(f'{p}/{t}')
        lines = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
        assert len(lines) >= len(re.findall(rb'^#print axioms ',raw,re.M)),name
        for decl,axioms in lines:
            ax = ' '.join(axioms.split())
            if p.name == 'bal':
                assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'},(decl,ax)
            seen.add(decl)
            audit.append(f'{p}/{name}\t{decl}\t{ax}')
assert {'V2.Coupling.Twelve.record','V2.Coupling.Fifteen.wallet',
        'V2.Coupling.Fifteen.Pool.journal','V2.Coupling.Fifteen.certificate',
        'V2.Coupling.Fifteen.Pool.replayRows','V2.Coupling.Fifteen.Pool.spend',
        'V2.Coupling.Fifteen.seeded','V2.Coupling.Fifteen.decision',
        'V2.Coupling.Fifteen.balancedBound','V2.Coupling.Fifteen.comparison',
        'V2.Coupling.Fifteen.Client.reserved','V2.Coupling.Fifteen.construction'} <= seen
for name,rows in [('runs',runs),('axioms',audit)]:
    text = '\n'.join(rows)+'\n'
    assert all('/' not in line.split('\t',1)[-1] for line in rows)
    Path(name+'.tsv').write_text(text)
    print(name,len(rows)-1)
