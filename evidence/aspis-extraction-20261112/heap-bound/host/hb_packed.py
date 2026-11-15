# Status: target not yet established. Put the 258 native mutant account/request records back into their Pool settlements.
from pathlib import Path
import json,copy,hashlib,csv
D=Path('/home/dombarker/project-offloads/future-version-20261111/hb');O=D/'packed-specs';O.mkdir(exist_ok=True)
rows=[]
for typ in ['transfer','withdrawal']:
 base=json.loads((D/f'specs2/{typ}-settle.spec.json').read_text())
 for p in sorted((D/'native-specs').glob(f'native-{typ}-*.spec.json')):
  n=json.loads(p.read_text());s=copy.deepcopy(base);s['name']='packed-'+p.name.removesuffix('.spec.json');s['status']='Status: target not yet established'
  req=bytes.fromhex(n['instruction']['data_hex']);original=bytes.fromhex(s['instruction']['data_hex']);assert len(original)>=len(req)
  s['instruction']['data_hex']=(req+original[len(req):]).hex()
  records={a['key']:a for a in n['accounts'] if a['key']!=n['payer']}
  assert set(records).issubset({a['key'] for a in s['accounts']})
  s['accounts']=[copy.deepcopy(records.get(a['key'],a)) for a in s['accounts']]
  q=O/(s['name']+'.spec.json');q.write_text(json.dumps(s)+'\n')
  rows.append(['Status: target not yet established',s['name'],p.name,hashlib.sha256(p.read_bytes()).hexdigest(),hashlib.sha256(q.read_bytes()).hexdigest()])
with (D/'packed-sources.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','case','native_spec','native_sha256','packed_sha256']);w.writerows(rows)
print('Status: target not yet established',len(rows),'packed native mutant cases')
