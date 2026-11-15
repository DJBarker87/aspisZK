#!/usr/bin/env python3
"""Status: target not yet established. Reuse round 2i concrete replay specifications."""
import hashlib,json,sys
from pathlib import Path
w,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
specs={p.name:p for p in (w/'sc-heapclosure/runs/cases-1/specs').glob('*.spec.json')}
for name in ['seq-001-deposit-into-0','seq-255-deposit-into-254','seq-256-deposit-into-255','seq-257-forest-checkpoint']:
 p=w/'f2/gen-1/specs-seq'/f'{name}.spec.json';specs[p.name]=p
assert len(specs)==81,len(specs)
for label in ['base','round2i','current']:
 d=out/label;d.mkdir()
 for name,p in sorted(specs.items()):
  s=json.loads(p.read_text());key=s.get('verifier',{}).get('program')
  for prog in s.get('programs',[]):
   if prog['key']==key:prog['elf']=str(w/'r2ib/out'/f'heap-{label}-deploy/artifacts/aspis_r1_cost_probe_program.so')
  (d/name).write_text(json.dumps(s,indent=1)+'\n')
print('Status: target not yet established; 81 specs per measurement copy')
for p in specs.values():print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
