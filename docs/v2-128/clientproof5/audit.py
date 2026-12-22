"""Generate the joint audit and verify each local source and run receipt."""
import hashlib
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
previous = (here.parent / 'clientproof4/runs.tsv').read_text().splitlines()[1:]
deps = [row.split('\t')[0] for row in previous if not row.startswith('proof4/AuditClientFour\t')]
modules = """PathWriter AmountWriter RouteBlocks RouteWalk RouteCommon RegionFrame RegionSchedule
WriterEquations WriterBridge SecretChecks ExternalResults WorkerCalls WorkerBoundary WriterBound15
DomainPairs DomainArithmetic DomainLevels DomainFill DomainReset DomainShape
DomainEncoding DomainRanges DomainFold DomainJobs DomainBound15
BlockOffset Filled EncodedJobs EncodedBound15 SecretExit ClientFiveBound15""".split()
root = Path('proof5')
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
modules.append('AuditClientFive')
audit_file = src / 'AuditClientFive.lean'
if sys.argv[1:] == ['--generate']:
    audit_file.write_text(audit)
    print(' '.join(modules))
    sys.exit()
assert audit_file.read_text() == audit
assert len(sys.argv) == 2 and re.fullmatch('[a-f0-9]{40}', sys.argv[1])
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for target in deps + ['proof5/' + m for m in modules]:
    pkg, m = target.split('/', 1)
    base = Path(pkg)
    log = (base/'logs'/(m+'.log')).read_text()
    assert not re.search(r'warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:',log), m
    receipt = (base/'logs'/(m+'.time')).read_text().strip()
    name,code,seconds,rss,swap,sha = receipt.split('\t')
    assert name == m and code == swap == '0' and float(seconds) > 0 and int(rss) > 0
    assert sha == hashlib.sha256((base/'src'/(m+'.lean')).read_bytes()).hexdigest(), m
    revision = sys.argv[1]
    if pkg != 'proof5':
        revision = "c320032ac9b950a5b01a0c7671428f6219b46f4d"
    else:
        for end,commit in [
            ('RegionSchedule','71a0d276e90bcb9b754125ceee5a7167cd0f5d08'),
            ('WriterBound15','10de41fda0a4d8d847c9f59456f35bb635f7561e'),
            ('DomainShape','904a754fc3371050d08dbabf58362451494cf3fa'),
            ('DomainBound15','4749737cb6850d962c7346ef869b223d2569b362'),
            ('EncodedBound15','231a34c10ffe741e2c347e5d41344530fe487bf6'),
            ('ClientFiveBound15','4f31b29e2eb03297404c4dd70d40520ed7707c18')]:
            if modules.index(m) <= modules.index(end):
                revision = commit
                break
    runs.append(pkg + '/' + receipt + '\t' + revision)
reports = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
assert [n for n, _ in reports] == names, (names[:2], reports[:2])
rows = ['theorem\taxioms']
for name, group in reports:
    rows.append(name + '\t' + ', '.join(sorted(x.strip() for x in group.split(',') if x.strip())))
old = (here.parent / 'clientproof4/axioms.tsv').read_text().splitlines()
before = next(r for r in old if r.startswith('V2.Coupling.Fifteen.submittedComparison' + chr(9)))
after = next(r for r in rows if r.startswith('V2.Coupling.Fifteen.clientFive' + chr(9)))
assert after.split(chr(9))[1] == before.split(chr(9))[1], "changed comparison axioms"
Path('runs.tsv').write_text('\n'.join(runs) + '\n')
Path('axioms.tsv').write_text('\n'.join(rows) + '\n')
print(len(runs)-1, 'runs and',len(reports),'axiom reports')
