# Status: target not yet established
from pathlib import Path
import sys,re,csv,collections,json
D=Path(sys.argv[1]);rows=[];markers={'0x48424245464f5245':'before','0x4842414654455200':'after'}
for folder in sys.argv[2:]:
 for p in (D/folder).glob('*.rust'):
  text=p.read_text();result=next((l.split(' ',1)[1] for l in text.splitlines() if l.startswith('result ')),'?');pending=[]
  for line in text.splitlines():
   vals=re.findall(r'0x[0-9a-f]+',line)
   if len(vals)==5 and vals[0] in markers:
    v=list(map(lambda x:int(x,16),vals));tag=markers[vals[0]]
    if tag=='before':pending.append(v)
    elif pending:
     b=pending.pop();rows.append(['Status: target not yet established',folder,p.stem,result,b[3],b[1],b[2],v[1]-b[1],b[3]-b[1]])
with (D/'measurements.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','set','case','transaction_result','limit','used','handler_ok','plant_delta','headroom']);w.writerows(rows)
by=collections.defaultdict(list)
for r in rows:
 if r[6]:by[(r[1],r[4])].append(r)
print('Status: target not yet established',len(rows),'probe pairs')
for k,rs in by.items():
 m=max(rs,key=lambda r:r[5]);print(k,'successful handlers',len(rs),'max',m[5],m[2],'headroom',m[-1], 'plants',sorted(set(r[7] for r in rs)))
print('transactions',collections.Counter((r[1],r[3]) for r in rows))
assert all(r[7]==4096 for r in rows),'plant must add exactly 4096'
