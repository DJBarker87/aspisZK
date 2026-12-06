#!/usr/bin/env python3
"""Host hash/index preflight before any Lean call; no object writes."""
import csv, hashlib, json, os, pathlib
w=pathlib.Path(os.environ['W'])
offloads=w.parent
base=offloads/'codex-pv-unify-20261125';cert=offloads/'codex-pv-unify-cert-20261125'
receipts=[json.loads(p.read_text()) for lane in (base,cert) for p in (lane/'receipts').glob('*/result.json')]
rows=list(csv.DictReader((w/'MANIFEST.tsv').open(),delimiter='\t'))
noncone=0
for r in rows:
    rel=pathlib.Path(*r['module'].split('.'))
    assert hashlib.sha256((w/'src'/rel.with_suffix('.lean')).read_bytes()).hexdigest()==r['sha256'],r['module']
    if r['cone']=='1':continue
    assert r['sha256']==r['baseline_sha256'],('noncone changed',r['module'])
    good=[x for x in receipts if x['target']==r['module'] and x['exit']==0 and x['source_sha256']==r['sha256']]
    assert good,('missing baseline receipt',r['module'])
    assert any((lane/'objects'/rel.with_suffix('.olean')).exists() for lane in (base,cert)),('baseline object missing',r['module'])
    noncone+=1
order=list(csv.DictReader((w/'ORDER.tsv').open(),delimiter='\t'))
pos={r['module']:i for i,r in enumerate(order)}
for r in rows:
    if r['module'] not in pos:continue
    for d in r['imports'].split(','):
        assert d not in pos or pos[d]<pos[r['module']],('bad order',r['module'],d)
(w/'PREFLIGHT-host.json').write_text(json.dumps(dict(sources=len(rows),noncone_receipts=noncone,cone=len(order),source_revision=(w/'SOURCE_REVISION').read_text().strip()))+'\n')
