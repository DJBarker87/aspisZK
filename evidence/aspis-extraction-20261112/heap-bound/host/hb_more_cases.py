# Status: target not yet established
from pathlib import Path
import json,copy,hashlib
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'hb';O=D/'more-specs';O.mkdir(exist_ok=True)
# Deposit maximum: rollover creates a page, prefunded one lamport forces the three-CPI branch.
s=json.loads((D/'specs2/seq-256-deposit-into-255.spec.json').read_text());s['name']='hb-deposit-rollover-prefunded1';key=s['instruction']['accounts'][3]['key']
# Determine new page from missing account in the sequence spec; current page exists, next fresh page is absent.
existing={a['key'] for a in s['accounts']};missing=[m['key'] for m in s['instruction']['accounts'] if m['key'] not in existing]
# System/token programs are loaded separately; only the new page is a missing non-program account in positions 2..3.
for i in [2,3]:
 k=s['instruction']['accounts'][i]['key']
 if k not in existing:key=k;break
s['accounts']=[a for a in s['accounts'] if a['key']!=key]+[dict(key=key,owner='11111111111111111111111111111111',lamports=1,data_hex='',executable=False)]
(O/(s['name']+'.spec.json')).write_text(json.dumps(s)+'\n')
# Trace the already successful maximum settlement to check its source-derived schedule.
s=json.loads((D/'specs2/withdrawal-N255-seed60-full-marker-one-lamport.spec.json').read_text())
(O/(s['name']+'.spec.json')).write_text(json.dumps(s)+'\n')
# All F2 sequence specs, including every deposit count 0..255. Do not replay an already measured spec.
Q=D/'sequence-specs';Q.mkdir(exist_ok=True)
for p in (W/'f2/gen-1/specs-seq').glob('*.spec.json'):
 if (D/'runs/replays2'/(p.name.replace('.spec.json','.rust'))).exists():continue
 s=json.loads(p.read_text());s['status']='Status: target not yet established';s['programs']=[x for x in s.get('programs',[]) if x['key']!=s['pool_program']]
 for x in s['programs']:
  if x['key']==s.get('verifier',{}).get('program'):x['elf']=str(D/'elf/verifier/aspis_r1_cost_probe_program.so')
 (Q/p.name).write_text(json.dumps(s)+'\n')
print('Status: target not yet established',len(list(Q.glob('*.spec.json'))),'additional sequence specs')
for folder in ['f2/r2i/adversarial-v2/specs','f2/r2i/adversarial/specs','f2/gen-1/specs-worst']:
 files=list((W/folder).glob('*'));print(folder,len(files),[p.name for p in files[:4]])
