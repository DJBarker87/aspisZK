#!/usr/bin/env python3
"""Status: target not yet established. Full per-step sequence comparison."""
import csv,copy,json,re,sys
from pathlib import Path
status='Status: target not yet established'
s=json.loads(Path(sys.argv[1]).read_text());out=Path(sys.argv[2]);a,b=s['results'];assert len(a['steps'])==len(b['steps'])==258
consumed=re.compile(r'^Program [1-9A-HJ-NP-Za-km-z]+ consumed [0-9]+ of [0-9]+ compute units$')
def same(a,b):
 return a['error']==b['error'] and a['state_full']==b['state_full'] and a['return_data']==b['return_data'] and [x for x in a['logs'] if not consumed.match(x)]==[x for x in b['logs'] if not consumed.match(x)]
# Every added comparison is first shown to detect a plant in the actual first step.
for field,value in [('error','R2I_PLANT'),('state_full',[]),('return_data',{'plant':True}),('logs',['R2I_PLANTED_LOG'])]:
 planted=copy.deepcopy(a['steps'][0]);planted[field]=value
 assert not same(a['steps'][0],planted),field
rows=[]
for i,(x,y) in enumerate(zip(a['steps'],b['steps'])):
 assert x['step']==y['step'] and same(x,y),(i,x['step'])
 assert x['error'] is None,(i,x['error'])
 rows.append(dict(status=status,index=i,step=x['step'],base_cu=x['transaction_cu'],round_cu=y['transaction_cu'],delta=y['transaction_cu']-x['transaction_cu'],full_state_equal=True,return_data_equal=True,logs_equal=x['logs']==y['logs'],logs_without_compute_equal=True))
with out.open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
print(status);print('258 steps per ELF; 0 failures; full states, transaction return data and non-compute logs equal; raw log differences',sum(not r['logs_equal'] for r in rows));print('four first-step plants detected')
