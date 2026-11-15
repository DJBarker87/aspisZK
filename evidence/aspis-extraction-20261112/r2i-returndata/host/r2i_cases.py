#!/usr/bin/env python3
"""Status: target not yet established. Copy the prior concrete transaction specs;
replace only the loaded verifier ELF to execute each coherent source pair.
"""
import json,sys,hashlib,csv
from pathlib import Path
w,out,base_v,round_v=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
specs={p.name:p for p in (w/'sc-heapclosure/runs/cases-1/specs').glob('*.spec.json')}
for name in ['seq-001-deposit-into-0','seq-255-deposit-into-254','seq-256-deposit-into-255','seq-257-forest-checkpoint']:
 p=w/'f2/gen-1/specs-seq'/f'{name}.spec.json';specs[p.name]=p
with (out/'source-specs.tsv').open('w') as f:
 writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(['status','path','sha256'])
 for p in specs.values(): writer.writerow(['Status: target not yet established',str(p),hashlib.sha256(p.read_bytes()).hexdigest()])
for label,verifier in [('base',base_v),('round',round_v)]:
 d=out/label;d.mkdir()
 for name,p in sorted(specs.items()):
  s=json.loads(p.read_text());key=s.get('verifier',{}).get('program')
  for prog in s.get('programs',[]):
   if prog['key']==key:prog['elf']=str(verifier)
  (d/name).write_text(json.dumps(s,indent=1)+'\n')
print('Status: target not yet established')
print('specs per pair',len(specs))
