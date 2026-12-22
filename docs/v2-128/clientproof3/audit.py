"""Generate the joint audit and verify each local source and run receipt."""
import hashlib
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
previous = (here.parent / 'clientproof2/runs.tsv').read_text().splitlines()[1:]
deps = [row.split('\t')[0] for row in previous if not row.startswith('proof/AuditClientTwo\t')]
modules = ("""ClientAmounts ClientValidation ClientInputs ClientDigests ClientWalk ClientOpening
ClientCommon ClientSnapshot ClientAppend ClientFrame ClientPreserve ClientOccupancy
ClientOutputs ClientBuild ClientB3 ClientRows ClientCopies ClientActive ClientFolded ClientReplay
ClientDecode ClientPacked ClientWriteWord ClientCoefficients ClientJobs ClientPrefix
ConstructedBound15""").split()
root = Path('proof3')
src = root / 'src'
names = []
for m in modules:
    text = (src / (m + '.lean')).read_text()
    for dep in re.findall(r'^import (\S+)', text, re.M):
        if dep in modules:
            assert modules.index(dep) < modules.index(m), (m, dep)
    assert not re.search(r'\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b', text), m
    scope = None
    for line in text.splitlines():
        if line.startswith('namespace '):
            scope = line.split()[1]
        if line.startswith('theorem '):
            assert scope
            names.append(scope + '.' + line.split()[1])
assert names and len(set(names)) == len(names)
audit = ''.join(f'import {m}\n' for m in modules) + '\nset_option pp.fullNames true\n'
audit += ''.join('#print axioms ' + name + '\n' for name in names)
modules.append('AuditClientThree')
audit_file = src / 'AuditClientThree.lean'
if sys.argv[1:] == ['--generate']:
    audit_file.write_text(audit)
    print(' '.join(modules))
    sys.exit()
assert audit_file.read_text() == audit
assert len(sys.argv) == 2 and re.fullmatch('[a-f0-9]{40}', sys.argv[1])
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for target in deps + ['proof3/' + m for m in modules]:
    pkg, m = target.split('/', 1)
    base = Path(pkg)
    log = (base/'logs'/(m+'.log')).read_text()
    assert not re.search(r'warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:',log), m
    receipt = (base/'logs'/(m+'.time')).read_text().strip()
    name,code,seconds,rss,swap,sha = receipt.split('\t')
    assert name == m and code == swap == '0' and float(seconds) > 0 and int(rss) > 0
    assert sha == hashlib.sha256((base/'src'/(m+'.lean')).read_bytes()).hexdigest(), m
    runs.append(pkg + '/' + receipt + '\t' + sys.argv[1])
reports = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
assert [n for n, _ in reports] == names, (names[:2], reports[:2])
rows = ['theorem\taxioms']
for name, group in reports:
    rows.append(name + '\t' + ', '.join(sorted(x.strip() for x in group.split(',') if x.strip())))
Path('runs.tsv').write_text('\n'.join(runs) + '\n')
Path('axioms.tsv').write_text('\n'.join(rows) + '\n')
print(len(runs)-1, 'runs and',len(reports),'axiom reports')
