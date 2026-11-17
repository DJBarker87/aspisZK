# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import os, subprocess, json
W=Path('/home/dombarker/project-offloads/future-version-20261111'); D=W/'x21env'; R=D/'runs/4d5140e0925'; driver=W/'x7/bin/fv_package_joint_r3a.py'
results=[]
for label,rel in [('extra-body','pool/aeneas/raw/AspisX2/Funs.lean'),('class','pool/externals.tsv')]:
 p=R/rel; original=p.read_bytes()
 if label=='extra-body':
  # Alter the body of a third, unreviewed declaration by an explicit let.
  text=original.decode(); import re
  m=next(m for m in re.finditer(r'^def ([^\s]+)[\s\S]*?:=\n',text,re.M) if m[1] not in ['pair_forest.decode_checkpoint_lanes_box_v1','vault.withdrawal_vault_authority_v1'])
  changed=(text[:m.end()]+'  let x21_planted_extra_body := ()\n'+text[m.end():]).encode()
 else:
  lines=original.decode().splitlines(); row=lines[1].split('\t'); row[3]='X21_PLANTED_BAD_CLASS'; lines[1]='\t'.join(row); changed=('\n'.join(lines)+'\n').encode()
 try:
  tmp=p.with_suffix('.plant-tmp'); tmp.write_bytes(changed); tmp.replace(p)
  attempt='X21ENV-r3a-plant-'+label
  rc=subprocess.run(['bash',str(W/'fv_slot.sh'),attempt,'120','python3',str(driver),'_package',str(R)],env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')).returncode
  assert rc!=0 and not (D/'joint').exists()
  assert 'audited input mismatch' in (W/'receipts'/attempt/'stderr.log').read_text()
  results.append({'plant':label,'attempt':attempt,'exit':rc,'result':'FIRED'})
 finally:
  tmp=p.with_suffix('.restore-tmp'); tmp.write_bytes(original); tmp.replace(p)
rc=subprocess.run(['bash',str(W/'x7/bin/fv_package_joint_r3a.sh'),str(D/'runs/other'),'--attempt-prefix','X21ENV-r3a-root'],capture_output=True,text=True)
(D/'record/r3a-root-plant.log').write_text(rc.stdout+rc.stderr)
assert rc.returncode!=0 and 'audited nonsymlink' in rc.stderr
results.append({'plant':'other-root','exit':rc.returncode,'result':'FIRED before compute'})
(D/'record/r3a-plants.json').write_text(json.dumps(results,indent=2)+'\n')
