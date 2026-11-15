# Status: target not yet established
from pathlib import Path
import json,copy
D=Path('/home/dombarker/project-offloads/future-version-20261111/hb');S=D/'specs';O=D/'worst-specs';O.mkdir(exist_ok=True)
b=json.loads((S/'pool-initialize.spec.json').read_text())
for variant in ['partial','full']:
 s=copy.deepcopy(b);s['name']='hb-initialize-all10-'+variant;s['status']='Status: target not yet established'
 targets=[s['instruction']['accounts'][i]['key'] for i in list(range(9))+[10]]
 for k in targets:
  s['accounts']=[a for a in s['accounts'] if a['key']!=k]
  size=512 if k==targets[0] else (165 if k==targets[-1] else 768)
  s['accounts'].append(dict(key=k,owner='11111111111111111111111111111111',lamports=1 if variant=='partial' else 100000000,data_hex='',executable=False))
 (O/(s['name']+'.spec.json')).write_text(json.dumps(s)+'\n')
# Preserve and rewrite measurement-ID replay specs separately. The identifier itself stays in proof/transcript.
M=D/'measurement-specs';M.mkdir(exist_ok=True)
for p in S.glob('*.spec.json'):
 s=json.loads(p.read_text())
 if s['pool_program']=='37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt':
  for prog in s.get('programs',[]):
   if prog['key']==s.get('verifier',{}).get('program'):prog['elf']=str(D/'meas-elf/aspis_r1_cost_probe_program.so')
  (M/p.name).write_text(json.dumps(s)+'\n')
print('Status: target not yet established',len(list(M.glob('*.spec.json'))),'measurement-ID specs')
