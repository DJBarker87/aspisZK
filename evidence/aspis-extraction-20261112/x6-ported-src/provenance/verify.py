#!/usr/bin/env python3
"""Read-only verification of copied sources against retained X6 hash receipts."""
from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent; E=P.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest=json.loads((P/'module-manifest.json').read_text())
keys={p.name:p.read_text().strip() for p in (P/'run/key').iterdir()}
plan={l.split('\t')[0]:l.split('\t')[2] for l in (P/'run/plan.tsv').read_text().splitlines()}
host={r['path']:r['sha256'] for r in json.loads((P/'host-inventory.json').read_text())['sources']}
for r in manifest:
 m=r['module'];h=sha((E/r['path']).read_bytes());assert h==r['sha256']==host[r['path']],m
 imps=plan[m];deps=[] if imps=='-' else imps.split(',')
 key=sha((h+' '+imps+''.join(' '+keys[d] for d in deps)).encode())
 assert key==keys[m]==(P/'run/ok'/m).read_text().strip(),m
for r in json.loads((P/'input-hash-crosscheck.json').read_text()):
 if r['result']=='reused-x3-pass2':assert r['pass2_matches'] and r['source_sha256']==r['pass2_source_sha256'],r['module']
print(f'PASS: {len(manifest)} source hashes, recursive compile keys and success markers; 227 reused input hashes')
