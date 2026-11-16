#!/usr/bin/env python3
"""Host-only coherent-source ledger audit; never accepts a stale affected edge."""
import csv,hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111');L=W/'p0/bind'
rows={r['module']:r for r in csv.DictReader((L/'records/impact.tsv').open(),delimiter='\t')}
ledger={r['module']:r for r in csv.DictReader((L/'ledger.tsv').open(),delimiter='\t') if r['exit']=='0'}
valid={};errors=[]
for m,r in ledger.items():
 p=L/'src'/(m.replace('.','/')+'.lean');o=L/'objs'/(m.replace('.','/')+'.olean')
 if not p.exists() or not o.exists() or o.is_symlink():errors.append([m,'missing source or corrected object']);continue
 if hashlib.sha256(p.read_bytes()).hexdigest()!=r['source_sha256']:errors.append([m,'source changed']);continue
 valid[m]=r
for m,r in valid.items():
 end=float((W/'receipts'/r['attempt']/'scope_wall').read_text().split()[1])
 start=float((W/'receipts'/r['attempt']/'scope_wall').read_text().split()[0])
 for d in set(rows.get(m,{}).get('imports','').split(',')) & rows.keys():
  if d not in valid:errors.append([m,d,'missing corrected predecessor']);continue
  de=float((W/'receipts'/valid[d]['attempt']/'scope_wall').read_text().split()[1])
  if de>start:errors.append([m,d,'predecessor newer than consumer'])
result=dict(valid_count=len(valid),registered_count=len(rows),errors=errors,valid=sorted(valid),remaining=sorted(rows.keys()-valid.keys()))
q=L/'records/round3-ledger-audit.json.new';q.write_text(json.dumps(result,indent=2)+'\n');q.replace(L/'records/round3-ledger-audit.json');print(json.dumps({k:v for k,v in result.items() if k not in ['valid','remaining']}));assert not errors
