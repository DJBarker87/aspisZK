"""Generate a joint axioms audit or verify focused Lean run receipts."""
from pathlib import Path
import hashlib
import re
import sys

client = ["AspisV2Client/" + m for m in ("TypesExternal", "Types", "FunsExternal", "Funs")]
prior = ('Bridge Encoding Digest Interval Loops Output Reassemble Length Ranges Builder '
         'ClientCells Forest Prepare Search Nonce Ledger Link Rows Tickets Coordinator').split()
modules = ('Durable RoundProof ClientPermutation Absorb Sponge Packing Calculations ClientLeaves '
           'Parents Climb Inactive Folded SharedClient ClientDispatch Sessions ClientHooks '
           'ClientDriver Callbacks Invocation ClientExecution ClientBound15 ClientMatrix WriteRows '
           'QuadRound QuadLoops WriteBlock WritePath WriteValues WriteSentinel SplitInput '
           'WriteHash WriteRate WriteSponge UpperRoots UpperPath PreparedPath').split()
if sys.argv[1:] == ['--prior']:
    print(*prior)
    sys.exit()
src = Path('proof/src')
names = []
for target in modules:
    text = (src / (target + '.lean')).read_text()
    for dep in re.findall(r'^import (\S+)', text, re.M):
        if dep in modules:
            assert modules.index(dep) < modules.index(target), (target, dep)
    assert not re.search(r'\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b', text), target
    scopes = set(re.findall(r'^namespace (\S+)', text, re.M))
    assert len(scopes) == 1, target
    scope = scopes.pop()
    names.extend(scope + '.' + name for name in re.findall(r'^theorem (\w+)', text, re.M))
    if target == 'SharedClient':
        names.extend(re.findall(r'^#print axioms (ClientHash\.\S+)', text, re.M))
assert names and len(set(names)) == len(names)
audit = ''.join(f'import {m}\n' for m in modules) + '\nset_option pp.fullNames true\n'
audit += ''.join('#print axioms ' + name + '\n' for name in names)
if sys.argv[1:] == ['--generate']:
    (src/'AuditClientTwo.lean').write_text(audit)
    print(' '.join(modules + ['AuditClientTwo']))
    sys.exit()
assert (src/'AuditClientTwo.lean').read_text() == audit
assert len(sys.argv) == 2 and re.fullmatch('[a-f0-9]{40}', sys.argv[1])
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for m in client + prior + modules + ['AuditClientTwo']:
    base = Path('client' if m in client else 'local' if m in prior else 'proof')
    log = (base/'logs'/(m+'.log')).read_text()
    assert not re.search(r'warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:',log), m
    receipt = (base/'logs'/(m+'.time')).read_text().strip()
    name,code,seconds,rss,swap,sha = receipt.split('\t')
    assert name == m and code == swap == '0' and float(seconds) > 0 and int(rss) > 0
    assert sha == hashlib.sha256((base/'src'/(m+'.lean')).read_bytes()).hexdigest()
    runs.append(str(base) + '/' + receipt + '\t' + sys.argv[1])
reports = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
assert [n for n, _ in reports] == names, (names[:2], reports[:2])
rows = ['theorem\taxioms']
for name, group in reports:
    rows.append(name + '\t' + ', '.join(sorted(x.strip() for x in group.split(',') if x.strip())))
Path('runs.tsv').write_text('\n'.join(runs) + '\n')
Path('axioms.tsv').write_text('\n'.join(rows) + '\n')
print(len(runs)-1, 'runs and',len(reports),'axiom reports')
