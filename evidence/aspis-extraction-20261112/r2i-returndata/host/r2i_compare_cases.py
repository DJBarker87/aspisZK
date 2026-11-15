#!/usr/bin/env python3
"""Status: target not yet established. Full outcome-field and log comparison.
Only the first metadata line and consumed-CU log lines are excluded from the
non-compute comparison. Raw logs are compared and reported independently.
"""
import csv,json,re,sys,copy
from pathlib import Path
STATUS='Status: target not yet established'
CONSUMED=re.compile(r'^# log Program [1-9A-HJ-NP-Za-km-z]+ consumed [0-9]+ of [0-9]+ compute units$')
def compare(a,b):
 def group(x,p):return [l for l in x if l.startswith(p)]
 return dict(result_equal=group(a,'result ')==group(b,'result '),
  return_data_equal=group(a,'return_data ')==group(b,'return_data '),
  accounts_equal=group(a,'account ')==group(b,'account '),
  cpis_equal=group(a,'cpi ')==group(b,'cpi '),
  logs_equal=group(a,'# log ')==group(b,'# log '),
  logs_without_compute_equal=[l for l in group(a,'# log ') if not CONSUMED.match(l)]==[l for l in group(b,'# log ') if not CONSUMED.match(l)])
def required(c):return all(v for k,v in c.items() if k!='logs_equal')
base,round_,out=map(Path,sys.argv[1:]);files=sorted(base.glob('*.rust'));assert files
first=files[0].read_text().splitlines()
# Plants before the first real pair: mutate each compared category independently.
plants=[]
for prefix,column in [('result ','result_equal'),('return_data ','return_data_equal'),('account ','accounts_equal'),('cpi ','cpis_equal'),('# log ','logs_without_compute_equal')]:
 p=first.copy();p.append(prefix+'R2I_PLANTED_CHANGE')
 assert not compare(first,p)[column],column
 plants.append({'status':STATUS,'column':column,'detected':True})
rows=[];bad=0
for p in files:
 a=p.read_text().splitlines();b=(round_/p.name).read_text().splitlines();c=compare(a,b)
 cu=lambda x:int(re.search(r'compute (\d+)',x[0]).group(1))
 row=dict(status=STATUS,case=p.stem,base_cu=cu(a),round_cu=cu(b),delta=cu(b)-cu(a),**c)
 rows.append(row);bad+=not required(c)
with out.open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
(out.with_suffix('.plants.json')).write_text(json.dumps(plants,indent=2)+'\n')
print(STATUS);print('cases',len(rows),'differing outcomes excluding consumed-CU logs',bad,'raw log differences',sum(not r['logs_equal'] for r in rows))
assert not bad,rows
