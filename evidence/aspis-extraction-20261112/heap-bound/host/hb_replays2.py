# Status: target not yet established
from pathlib import Path
import json,copy,hashlib
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'hb';O=D/'specs2';O.mkdir(exist_ok=True)
V=str(D/'elf/verifier/aspis_r1_cost_probe_program.so');M=str(D/'meas-elf/aspis_r1_cost_probe_program.so')
sources={p.name:p for p in (W/'sc-heapclosure/runs/cases-1/specs').glob('*.spec.json')}
for p in (W/'f2/gen-1/specs-worst').glob('*.spec.json'):sources[p.name]=p
for name in ['seq-001-deposit-into-0','seq-255-deposit-into-254','seq-256-deposit-into-255','seq-257-forest-checkpoint']:
 p=W/'f2/gen-1/specs-seq'/f'{name}.spec.json';sources[p.name]=p
with (D/'replays2-sources.tsv').open('w') as f:
 f.write('status\tname\tpath\tsha256\n')
 for name,p in sorted(sources.items()):
  s=json.loads(p.read_text());s['status']='Status: target not yet established';s['programs']=[prog for prog in s.get('programs',[]) if prog['key']!=s['pool_program']]
  v=M if s['pool_program']=='37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt' else V
  for prog in s['programs']:
   if prog['key']==s.get('verifier',{}).get('program'):prog['elf']=v
  (O/name).write_text(json.dumps(s)+'\n');f.write('\t'.join(['Status: target not yet established',name,str(p),hashlib.sha256(p.read_bytes()).hexdigest()])+'\n')
# Worst initialize: every PDA plus the vault prefunded, and every creation needs a topup.
O2=D/'worst-specs2';O2.mkdir(exist_ok=True)
b=json.loads((O/'pool-initialize.spec.json').read_text())
for variant in ['partial','full']:
 s=copy.deepcopy(b);s['name']='hb-initialize-all10-'+variant
 targets=[s['instruction']['accounts'][i]['key'] for i in list(range(9))+[10]]
 for k in targets:
  s['accounts']=[a for a in s['accounts'] if a['key']!=k]
  s['accounts'].append(dict(key=k,owner='11111111111111111111111111111111',lamports=1 if variant=='partial' else 100000000,data_hex='',executable=False))
 (O2/(s['name']+'.spec.json')).write_text(json.dumps(s)+'\n')
for p in (D/'native-specs').glob('close-*.spec.json'):
 s=json.loads(p.read_text());s['name']='funded-'+s['name'];s['accounts'][1]['lamports']=10000000
 (O2/(s['name']+'.spec.json')).write_text(json.dumps(s)+'\n')
print('Status: target not yet established',len(sources),'replay specs, 2 initialize shapes and 3 funded closes')
