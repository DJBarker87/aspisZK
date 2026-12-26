"""Generate the joint audit and verify each local source and run receipt."""
import hashlib
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
previous = (here.parent / 'clientproof3/runs.tsv').read_text().splitlines()[1:]
deps = [row.split('\t')[0] for row in previous if not row.startswith('proof3/AuditClientThree\t')]
modules = """ClientTable ClientConstructor ClientAllocation AllocatedBound15
ClientBoth ClientLists8 ClientTrees8 ClientPayment8 ClientBuilder8 ClientAfter ClientRequest
ClientPublic RequestBound15 ClientBits ClientDifference ClientBalance ClientRetention
ClientConservation ClientFamilies FamilyBound15 ClientScratch ClientCommitments ClientBuffers
ClientReduce ClientLevels ClientLeafHash ClientProgress ClientWidths ClientRanges ClientFoldRange
ClientScheduled ClientReady ClientResume ClientAttempt ScheduledBound15
ClientPayload ClientSubmission ClientTasks SubmittedBound15""".split()
root = Path('proof4')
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
modules.append('AuditClientFour')
audit_file = src / 'AuditClientFour.lean'
if sys.argv[1:] == ['--generate']:
    audit_file.write_text(audit)
    print(' '.join(modules))
    sys.exit()
assert audit_file.read_text() == audit
assert len(sys.argv) == 2 and re.fullmatch('[a-f0-9]{40}', sys.argv[1])
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for target in deps + ['proof4/' + m for m in modules]:
    pkg, m = target.split('/', 1)
    base = Path(pkg)
    if pkg != 'proof4' and Path('prep').exists():
        base = Path('prep')/pkg
    log = (base/'logs'/(m+'.log')).read_text()
    assert not re.search(r'warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:',log), m
    receipt = (base/'logs'/(m+'.time')).read_text().strip()
    name,code,seconds,rss,swap,sha = receipt.split('\t')
    assert name == m and code == swap == '0' and float(seconds) > 0 and int(rss) > 0
    assert sha == hashlib.sha256((base/'src'/(m+'.lean')).read_bytes()).hexdigest(), m
    revision = sys.argv[1]
    if pkg != 'proof4':
        revision = "eaa108ba694ecdd77d927640c339b2179e5b3248"
    else:
        for end,commit in [
            ('AllocatedBound15','60380bb91ddc2c160c695599803253b46438f4ec'),
            ('RequestBound15','0302ccd51b7e16408f9f5d4f83b39fe6fc39e30f'),
            ('FamilyBound15','936c2eba9392c1ca22277d72b7c77601b2a33093'),
            ('ClientProgress','2c2a2cb0eefb508e35b449c6e3f73b374f9f00e7'),
            ('ScheduledBound15','6128c916da389216818cee83c7714d7f751505ea')]:
            if modules.index(m) <= modules.index(end):
                revision = commit
                break
    runs.append(pkg + '/' + receipt + '\t' + revision)
reports = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
assert [n for n, _ in reports] == names, (names[:2], reports[:2])
rows = ['theorem\taxioms']
for name, group in reports:
    rows.append(name + '\t' + ', '.join(sorted(x.strip() for x in group.split(',') if x.strip())))
Path('runs.tsv').write_text('\n'.join(runs) + '\n')
Path('axioms.tsv').write_text('\n'.join(rows) + '\n')
print(len(runs)-1, 'runs and',len(reports),'axiom reports')
