#!/usr/bin/env python3
"""Status: target not yet established. Compare the complete added F3 fields."""
import json,copy,csv,re,sys
from pathlib import Path
status='Status: target not yet established'
a,b=map(lambda p:json.loads(Path(p).read_text()),sys.argv[1:3]);out=Path(sys.argv[3])
consumed=re.compile(r'^Program [1-9A-HJ-NP-Za-km-z]+ consumed [0-9]+ of [0-9]+ compute units$')
def same(a,b):return all(a[k]==b[k] for k in ['error','post_full','return_data','cpis']) and [x for x in a['logs'] if not consumed.match(x)]==[x for x in b['logs'] if not consumed.match(x)]
# Plants on actual first-run values, before the real comparisons.
first=a['runs'][0]['deployed']
for field,value in [('error','R2I_PLANT'),('post_full',[]),('return_data',{'plant':True}),('cpis',['R2I_PLANT']),('logs',['R2I_PLANT'])]:
 p=copy.deepcopy(first);p[field]=value;assert not same(first,p),field
rows=[]
for x,y in zip(a['runs'],b['runs']):
 assert x['name']==y['name']
 for budget,key in [('raised','deployed'),('1400000','deployed_at_1400000')]:
  u,v=x[key],y[key];assert same(u,v),(x['name'],budget)
  rows.append(dict(status=status,case=x['name'],budget=budget,base_cu=u['transaction_cu'],round_cu=v['transaction_cu'],delta=v['transaction_cu']-u['transaction_cu'],error=u['error'],full_state_equal=True,return_data_equal=True,cpis_equal=True,logs_equal=u['logs']==v['logs'],logs_without_compute_equal=True))
assert len(rows)==30
with out.open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
print(status);print('15 scenarios, two budgets: 30 comparisons; full states, final return data, CPI lists and non-compute logs equal; raw log differences',sum(not r['logs_equal'] for r in rows));print('five first-run plants rejected')
