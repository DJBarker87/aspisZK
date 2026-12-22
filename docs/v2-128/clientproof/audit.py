"""Generate a joint axioms audit or verify focused Lean run receipts."""
from pathlib import Path
import hashlib
import re
import sys

client = ["AspisV2Client/" + m for m in ("TypesExternal", "Types", "FunsExternal", "Funs")]
modules = ("Bridge Encoding Digest Interval Loops Output Reassemble Length Ranges "
           "Builder Cells Forest Prepare Search Nonce Client15 Ledger Link Rows Tickets Coordinator").split()
revision = '3d7b0cb2c3cc3df23c85b7853d3ec42d2965334d'
src = Path("local/src")
names = []
for target in modules:
    if target == 'Client15':
        continue
    text = (src / (target + '.lean')).read_text()
    assert not re.search(r'\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b', text), target
    scopes = set(re.findall(r'^namespace (\S+)', text, re.M))
    assert len(scopes) == 1, target
    scope = scopes.pop()
    names.extend(scope + '.' + name for name in re.findall(r'^theorem (\w+)', text, re.M))
assert names and len(set(names)) == len(names)
audit = ''.join(f'import {m}\n' for m in modules) + '\nset_option pp.fullNames true\n'
audit += ''.join('#print axioms ' + name + '\n' for name in names)
if sys.argv[1:] == ['--generate']:
    (src/'CheckClient.lean').write_text(audit)
    print(' '.join(modules + ['CheckClient']))
    sys.exit()
assert (src/'CheckClient.lean').read_text() == audit
assert len(sys.argv) == 2 and re.fullmatch('[a-f0-9]{40}', sys.argv[1])
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for m in client + modules + ['CheckClient']:
    base = Path('client' if m in client else 'local')
    log = (base/'logs'/(m+'.log')).read_text()
    assert not re.search(r'warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:',log), m
    receipt = (base/'logs'/(m+'.time')).read_text().strip()
    name,code,seconds,rss,swap,sha = receipt.split('\t')
    assert name == m and code == swap == '0' and float(seconds) > 0 and int(rss) > 0
    assert sha == hashlib.sha256((base/'src'/(m+'.lean')).read_bytes()).hexdigest()
    rev = sys.argv[1] if m in ("Rows", "CheckClient") else revision
    if m == "Search":
        rev = "b5bda417f9a35c2140acfde15e9e5c2e965d18b0"
    runs.append(receipt + '\t' + rev)
reports = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
assert [n for n, _ in reports] == names, (names[:2], reports[:2])
rows = ['theorem\taxioms']
for name, group in reports:
    rows.append(name + '\t' + ', '.join(sorted(x.strip() for x in group.split(',') if x.strip())))
Path('runs.tsv').write_text('\n'.join(runs) + '\n')
Path('axioms.tsv').write_text('\n'.join(rows) + '\n')
print(len(runs)-1, 'runs and',len(reports),'axiom reports')
