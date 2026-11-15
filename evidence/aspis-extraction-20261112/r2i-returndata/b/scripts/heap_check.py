#!/usr/bin/env python3
"""Status: target not yet established. Finite three-way verifier heap observations."""
import copy,csv,json,re,sys
from pathlib import Path
D=Path(sys.argv[1])
PAT=re.compile(r'0x5232494248454150,\s*0x([0-9a-f]+),\s*0x([0-9a-f]+),\s*0x([0-9a-f]+),\s*0x([0-9a-f]+)',re.I)
def probe(log):
 matches=PAT.findall(log);assert len(matches)==1,('probe count',len(matches))
 position,used,ok,length=[int(v,16) for v in matches[0]]
 assert ok==1 and length==256*1024,(ok,length)
 assert position+used==0x300000000+length,(position,used)
 return used
def values(rows):
 assert rows,'no accepted settlements'
 for r in rows:
  assert r['current']==r['base'],r
  assert r['round2i']-r['base']==792,r
sample='0x5232494248454150, 0x30003ff9c, 0x64, 0x1, 0x40000'
assert probe(sample)==100
for name,check,arg in [
 ('missing probe',probe,''),
 ('current heap regression',values,[dict(base=100,round2i=892,current=101)]),
 ('round2i delta error',values,[dict(base=100,round2i=893,current=100)])]:
 try:check(arg)
 except AssertionError:print(name+' plant: rejected')
 else:raise AssertionError(name+' plant escaped')
rows=[];selected={}
for label in ['base','round2i','current']:
 out={}
 for p in sorted((D/f'cases-{label}').glob('*.rust')):
  spec=json.loads((D/'specs'/label/(p.stem+'.spec.json')).read_text())
  text=p.read_text()
  if '\nresult ok\n' in text and spec.get('verifier',{}).get('program'):
   out['cases:'+p.stem]=probe(text)
 f3=json.loads((D/f'f3-{label}/runs.json').read_text())
 for r in f3['runs']:
  if not any(op in r['name'] for op in ['transfer','withdrawal']):continue
  for budget,key in [('raised','deployed'),('1400000','deployed_at_1400000')]:
   run=r[key]
   if run['error'] is None:out['f3:'+r['name']+':'+budget]=probe('\n'.join(run['logs']))
 selected[label]=out
assert set(selected['base'])==set(selected['round2i'])==set(selected['current']),{k:list(v) for k,v in selected.items()}
for key in sorted(selected['base']):rows.append(dict(status='Status: target not yet established',case=key,**{label:selected[label][key] for label in selected}))
values(rows)
with (D/'heap.tsv').open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
summary=dict(status='Status: target not yet established',accepted_settlement_observations=len(rows),figures={label:sorted(set(x[label] for x in rows)) for label in selected},maxima={label:max(x[label] for x in rows) for label in selected})
(D/'heap-summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
