"""Check every selected input against both the archive and the release manifest."""
from pathlib import Path
import hashlib
import re
import shutil
import sys

manifest = Path(__file__).with_name('HVZK-SHA256SUMS')
work = Path(sys.argv[1])
pkg = work / 'packages'
wrapper = pkg / 'wrapper/src/WrapD'
wrapper.mkdir(parents=True, exist_ok=True)
for stem in ('Types', 'Funs'):
    name = stem + '.lean'
    shutil.copyfile(work / 'emit-wrapper/raw/WrapD' / name, wrapper / name)
    bridge = stem + 'External.lean'
    source = work / 'pin/proofs/extracted/page-wrapper/WrapD' / bridge
    if re.search(r'^\s*(?:(?:private|public|protected|noncomputable)\s+)*axioms?\b', source.read_text(), re.M):
        sys.exit(f'check bridge for axiom declarations: {bridge}')
    shutil.copyfile(source, wrapper / bridge)

packages = {'AspisX1': ['verifier'], 'AspisX2': ['pool'], 'ProverAspis': ['client-quick'],
            'AspisShared': ['verifier', 'pool'], 'WrapD': ['wrapper']}
expected = set()
lines = []
for row in manifest.read_text().splitlines():
    digest, path = row.split('  ')
    ns, name = Path(path).parts[-2:]
    pin = (work / 'pin' / path).read_bytes()
    for p in packages[ns]:
        fresh = pkg / p / 'src' / ns / name
        data = fresh.read_bytes()
        if data != pin or hashlib.sha256(data).hexdigest() != digest:
            sys.exit(f'byte mismatch: {p} {path}')
        expected.add(fresh)
    kind = ('bridge' if ns == 'WrapD' and 'External' in name else
            'shared' if ns == 'AspisShared' else 'generated')
    lines.append(f'{kind}\t{digest}\t{path}')
if len(lines) != 18 or len(expected) != 20 or expected != set(pkg.glob('*/src/**/*.lean')):
    sys.exit('incomplete or unexpected package contents')
(work / 'comparison.tsv').write_text('\n'.join(lines) + '\n')
print('ALL 18 INPUTS BYTE-IDENTICAL (14 generated, 2 shared, 2 hand-authored)')
