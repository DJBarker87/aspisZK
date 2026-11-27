#!/usr/bin/env python3
"""Fail closed on cone imports: a prior-walk object is never an alternative."""
import csv, hashlib, json, os, pathlib, sys
w = pathlib.Path(os.environ['W'])
rows = {r['module']: r for r in csv.DictReader((w/'MANIFEST.tsv').open(), delimiter='\t')}
module = sys.argv[1]
todo = [module] if module in rows else [line.split()[1] for line in
    (w/'src'/(module+'.lean')).read_text().splitlines() if line.startswith('import ') and line.split()[1] in rows]
seen = set()
receipts = [json.loads(p.read_text()) for p in (w/'receipts').glob('*/result.json')]
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m)
    r = rows[m]
    rel = pathlib.Path(*m.split('.'))
    src = w/'src'/rel.with_suffix('.lean')
    assert hashlib.sha256(src.read_bytes()).hexdigest() == r['sha256'], ('source drift', m)
    if r['cone'] == '1' and m != module:
        accepted = [x for x in receipts if x['target'] == m and x['exit'] == 0 and x['source_sha256'] == r['sha256']]
        obj = w/'objects'/rel.with_suffix('.olean')
        assert accepted and obj.exists(), ('CONE FALLBACK FORBIDDEN', module, m)
        assert any(hashlib.sha256(obj.read_bytes()).hexdigest() == x['object_sha256'] for x in accepted), ('cone object drift', m)
    todo.extend(d for d in r['imports'].split(',') if d in rows)
src = w/'src'/pathlib.Path(*module.split('.')).with_suffix('.lean')
digest = hashlib.sha256(src.read_bytes()).hexdigest()
same = [x for x in receipts if x['target']==module and x['source_sha256']==digest]
if os.environ.get('ROOTSWITCH_BIN_ONEOFF') == 'approved':
    assert module == 'BinHonestStartFrames' and len(same)==1 and same[0]['exit'] != 0
    log=(w/'receipts'/same[0]['run']/'output').read_text(errors='replace').lower()
    assert any(x in log for x in ('memory', 'killed', 'oom')), 'one-off requires recorded memory failure'
else:
    assert not same, ('unchanged retry forbidden', module)
