# Status: target not yet established. Compare all 46 native successes with their packed Pool outcomes.
from pathlib import Path
import json,csv,re
D=Path('/home/dombarker/project-offloads/future-version-20261111/hb');rows=[]
def outcome(p):return next(l.removeprefix('result ') for l in p.read_text().splitlines() if l.startswith('result '))
for p in sorted((D/'runs/native').glob('native-*.rust')):
 if outcome(p)!='ok':continue
 typ=p.stem.split('-')[1];q=D/'runs/packed'/('packed-'+p.name);r=outcome(q)
 s=json.loads((D/'native-specs'/(p.stem+'.spec.json')).read_text());base=json.loads((D/'native-specs'/f'native-{typ}-000.spec.json').read_text());diff=[]
 for i,(a,b) in enumerate(zip(s['accounts'],base['accounts'])):
  x,y=bytes.fromhex(a['data_hex']),bytes.fromhex(b['data_hex'])
  for j,(xx,yy) in enumerate(zip(x,y)):
   if xx!=yy:diff.append(f'account{i} data[{j}]: {yy:02x}->{xx:02x}')
 for j,(x,y) in enumerate(zip(bytes.fromhex(s['instruction']['data_hex']),bytes.fromhex(base['instruction']['data_hex']))):
  if x!=y:diff.append(f'request[{j}]: {y:02x}->{x:02x}')
 rows.append(['Status: target not yet established',p.stem,'ok',r,'; '.join(diff) or 'unmutated'])
with (D/'final/native-to-pool.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','case','native_result','packed_result','mutation']);w.writerows(rows)
assert len(rows)==46;assert sum(r[3]=='ok' for r in rows)==42
print('Status: target not yet established. 46 native successes; 42 packed successes; four rejected by Pool checks:')
for r in rows:
 if r[3]!='ok':print('\t'.join(r))
