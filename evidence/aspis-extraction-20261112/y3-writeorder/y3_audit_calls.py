#!/usr/bin/env python3
"""Status: target not yet established. Audit captured Y3 call-step reports; nothing proved."""
import hashlib
import json
import re
import sys
from pathlib import Path

base = Path(__file__).resolve().parent
out = Path(sys.argv[1])
exits = dict(line.split('\t') for line in (out / 'exits.tsv').read_text().splitlines())
assert exits['patch'] == '0'
for plant_set in ['pool-final', 'pool', 'verifier']:
    assert exits['plant-make-' + plant_set] == '0'
rows = ['Status: target not yet established', 'report\tgate\tc1 differing handlers\tother FAIL diagnostics']

def report(path):
    text = path.read_text()
    matches = re.findall(r'^gate .*: (pass|FAIL)$', text, re.M)
    assert len(matches) == 1, (path, matches)
    current, changed = None, []
    for line in text.splitlines():
        m = re.match(r'  (AS8I|AS8C|AS8D|ASQ8|close \(7\)) .*\(emitted ', line)
        if m:
            current = m[1]
        if 'c1 completing paths against the reference: DIFFER' in line:
            assert current is not None, path
            changed.append(current)
    diagnostics = re.findall(r'^.*\bFAIL\b.*$', text, re.M)
    diagnostics = [x.strip() for x in diagnostics if not x.startswith('gate ')]
    rows.append('\t'.join((str(path.relative_to(out)), matches[0], ','.join(changed) or '-', ' | '.join(diagnostics) or '-')))
    return matches[0], changed, diagnostics

for emission in ['final-80a44547ef4', 'r2f-43f80fd9d67', '4dceeaab48e', 'd78cbfaa403', 'head-0e08c52c3ca']:
    for program in ['pool', 'verifier']:
        assert exits[f'{emission}-g5-{program}'] == '0'
        verdict, changed, diagnostics = report(out / emission / 'gates' / f'v-writeorder-seq-{program}.txt')
        assert (verdict, changed, diagnostics) == ('pass', [], []), emission
for program in ['pool', 'verifier']:
    assert exits[f'frozen-ref-{program}'] == '0'
    assert exits[f'frozen-ref-compare-{program}'] == '0'
assert exits['x2c-c9-seq-pool'] == '0'
assert report(out / 'x2c-c9-seq-pool.txt') == ('pass', [], [])

expected = {'CI': ['AS8I'], 'CC': ['AS8C'], 'CD': ['AS8D'], 'CS': ['ASQ8'], 'NC': []}
plants = sorted(out.glob('plant-*-seq.txt'))
assert len(plants) == 17, len(plants)
for path in plants:
    code = path.name.split('-')[1]
    verdict, changed, diagnostics = report(path)
    assert exits[path.stem] == ('0' if code in ['NC', 'N1', 'NV1'] else '1'), path
    assert verdict == ('pass' if code in ['NC', 'N1', 'NV1'] else 'FAIL'), path
    if code in expected:
        assert changed == expected[code], (path, changed)

hashes = {}
for line in (out / 'inputs.sha256').read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    hashes[name] = digest
for name in ['fv_emit_writeseq.py', 'fv_emit_gate_writeorder_seq.py']:
    remote = next(digest for path, digest in hashes.items() if path.endswith('/r2f-bin-calls/' + name))
    assert hashlib.sha256((base / name).read_bytes()).hexdigest() == remote, name
for remote_path, digest in hashes.items():
    if '/y3/bin3/' not in remote_path:
        continue
    name = Path(remote_path).name
    candidates = [base / name, base / 'reference' / name, base / 'patches' / name]
    local = [path for path in candidates if path.is_file()]
    assert len(local) == 1, name
    assert hashlib.sha256(local[0].read_bytes()).hexdigest() == digest, name
for program in ['pool', 'verifier']:
    frozen = json.loads((base / 'reference' / f'reference-frozen-{program}-calls-3d700effcab.json').read_text())
    host = json.loads((out / f'ref-{program}-host.json').read_text())
    frozen.pop('source')
    host.pop('source')
    assert frozen == host, program
assert not list(out.rglob('*.lean'))
(out / 'audit.tsv').write_text('\n'.join(rows) + '\n')
print('\n'.join(rows))
print('Audit assertions passed; tool record, nothing proved.')
