"""Use only the balanced descendants of P11.PublicReads in the wallet proof."""
from pathlib import Path
import os
import subprocess
import sys
from hashlib import sha256

v = Path(__file__).resolve().parents[1]
out = Path('src')
subprocess.run([sys.executable, '-B', v/'coupling14/stage.py'], check=True)
prior = (v/'coupling14/runs.tsv').read_text().splitlines()[1:]
targets = []
for row in prior:
    m, *_, expected = row.split('\t')
    p = out/(m+'.lean')
    assert sha256(p.read_bytes()).hexdigest() == expected, m
    if m == 'Guard12':
        p.unlink()  # staged in the balanced package
        continue
    if m in ('Canonical14','Input14','Bridge14'):
        continue
    t = p.read_text().replace('import Priv3.RunningPrivacy','import Model12')
    t = t.replace('import Priv3.UniformLaws','import B12UniformLaws')
    t = t.replace('StrictRank.publishes ', 'StrictRank.publishes12 ')
    if m == 'RetryLaw':
        # Only three probability lemmas are needed from the older simulator.
        u = (Path(os.environ['MAIN'])/'src/Priv3/Priv/P16/SimOracle.lean').read_text()
        def part(a,b):
            i = u.index(a)
            return u[i:u.index(b,i)]
        frag = (part('noncomputable section','local notation "M"') +
                part('theorem yes_le_one','theorem avg_ite_le_chance_add') +
                part('theorem bind_uniform_equiv','theorem uniform_prod_bind_fst'))
        t = t.replace('import Priv3.Priv.P16.SimOracle',frag+'end V2.SimSound3\nend')
    if m == 'Log14':
        t = t[:t.index('def needed12')] + t[t.index('def log12'):]
        t = t.replace('fill12 e c w H (8 * widthAttempt) order.symm (fun _ => none)',
                      'MultiRho3.logOf e H c w')
    p.write_text(t)
    targets.append(m)
print('\n'.join(targets))
