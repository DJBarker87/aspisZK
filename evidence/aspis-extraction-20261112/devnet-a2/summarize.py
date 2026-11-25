#!/usr/bin/env python3
"""Status: target not yet established. Export recorded transaction CUs; no RPC."""
import csv, hashlib, json, math, pathlib, sys
root=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);out.mkdir(exist_ok=True)
rows=[]
for name,path in [('loader',root/'loader-public/transactions.json'),('loader-write',root/'loader-public/loader-writes.json'),('old-pool',root/'old-pool/public/transactions.json'),('new-pool',root/'new-pool/public/transactions.json')]:
    for row in json.loads(path.read_text()):rows.append(dict(scope=name,**row))
with (out/'CU.tsv').open('w') as f:
    writer=csv.writer(f,delimiter='\t');writer.writerow(['scope','step','outcome','signature','slot','CU','simulation_CU','signed_bytes_sha256'])
    for r in rows:writer.writerow([r['scope'],r['label'],r.get('outcome'),r['signature'],r.get('slot'),r.get('compute_units'),r.get('simulation_compute_units'),r['signed_bytes_sha256']])
new=json.loads((root/'new-pool/public/transactions.json').read_text())
# Session labels delimit the sequential source flow. Each terminal is the only
# high-CU payment in its session. Retain the raw labels/CU rows in the full table.
selected=[r for r in new if r['label'] in ['pool-init','deposit','checkpoint-0','checkpoint-1','verifier-refund']]
session=0;terminal=[]
for r in new:
    if r['label'].startswith('session-funding-'):session+=1
    if r['label']=='payment' and (r.get('compute_units') or 0)>100000:
        terminal.append(dict(kind='transfer' if session==1 else 'withdrawal',**r))
def complete_check(data):
    assert all(r['outcome']=='finalized' and r['slot'] is not None and r['compute_units'] is not None for r in data)
    assert sum(r['label']=='checkpoint-0' for r in data)==1
    assert sum(r['label']=='checkpoint-1' for r in data)==1
# Show this completion check fires on a planted missing checkpoint before real pass.
try:complete_check([r for r in new if r['label']!='checkpoint-1'])
except AssertionError:planted='fired'
else:raise AssertionError('planted missing checkpoint did not fire')
complete_check(new)
assert len(terminal)==2 and terminal[0]['kind']=='transfer' and terminal[1]['kind']=='withdrawal'
result=json.loads((root/'new-pool/public/result.json').read_text())
before=json.loads((root/'old-pool/public/old-spend-before.json').read_text())['simulation']['value']
after=json.loads((root/'old-spend-after-restart.json').read_text())['simulation']['value']
summary=dict(status='Status: target not yet established',new_pool_finalized_transactions=len(new),key_operations=selected+terminal,asset_result=result,
 old_spend=dict(before_error=before['err'],before_CU=before.get('unitsConsumed'),after_error=after['err'],after_CU=after.get('unitsConsumed'),sent=False,expected_rejection_established=after['err'] is not None),
 completion_check=dict(planted_missing_checkpoint=planted,real='passed'),nothing_proved=True)
(out/'SUMMARY.json').write_text(json.dumps(summary,indent=2))
print(json.dumps(dict(status=summary['status'],new_pool_finalized_transactions=len(new),old_spend=summary['old_spend'],asset_result=result),indent=2))
