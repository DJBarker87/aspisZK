"""Collect source-specific Lean timing and axiom records from a focused run."""
from pathlib import Path
from hashlib import sha256
import re

if not __debug__:
    raise RuntimeError("run without -O")
runs = ['target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256']
audit = ['target\tdeclaration\taxioms']
seen = set()
for p in map(Path,['balanced','link']):
    for name in (p/'newlist').read_text().split():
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
            if p.name == 'balanced':
                assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'},(decl,ax)
            seen.add(decl)
            audit.append(f'{p}/{name}\t{decl}\t{ax}')
assert {'V2.Coupling.Twelve.record','V2.Coupling.Twelve.publishedBodies',
        'V2.Coupling.R3.Stop12.returned','V2.Coupling.History.combined',
        'V2.ComposeCoupled.R3.Nine.sameKey'} <= seen
for name,rows in [('runs',runs),('axioms',audit)]:
    text = '\n'.join(rows)+'\n'
    assert '/home/' not in text and '/Users/' not in text
    Path(name+'.tsv').write_text(text)
    print(name,len(rows)-1)
