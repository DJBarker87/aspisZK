#!/usr/bin/env python3
"""Status: target not yet established. Compile changed bytes only, X21."""
from pathlib import Path
import hashlib,json,subprocess,shlex,sys,time
W='/home/dombarker/project-offloads/future-version-20261111'
D=W+'/state-rekey/round11'
remote='dombarker@100.108.41.90'
base=Path('docs/research/future-version')
module=sys.argv[1]
src=base/'lean/refine'/(module+'.lean')
sha=hashlib.sha256(src.read_bytes()).hexdigest()
record=base/'refine/STATE-ROUND11-COMPILES.json'
rows=json.loads(record.read_text()) if record.exists() else []
assert not any(r['module']==module and r['source_sha256']==sha for r in rows), 'unchanged bytes already attempted'
lp=W+'/state-rekey/objs-x21:'+W+'/p0/rekey/objs-x21:'+(base/'env/x21/lean_path_pool_bind.txt').read_text().strip()
assert '$' not in lp and 'rebuild-x20' not in lp.lower()
attempt='STATE1-r11-'+module.removeprefix('AspisState').lower()+'-'+str(time.time_ns())
subprocess.run(['ssh','-o','BatchMode=yes',remote,'mkdir -p '+D+'/src '+D+'/receipts'],check=True)
subprocess.run(['scp','-q',str(src),remote+':'+D+'/src/'+module+'.lean'],check=True)
cmd=[W+'/fv_slot.sh',attempt,'60','/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false','-R',D+'/src','-o',W+'/state-rekey/objs-x21/'+module+'.olean',D+'/src/'+module+'.lean']
command='env FV_CAP_G=8 LEAN_PATH='+shlex.quote(lp)+' bash '+shlex.join(cmd)
r=subprocess.run(['ssh','-o','BatchMode=yes',remote,command],text=True,capture_output=True)
receipt=subprocess.run(['ssh','-o','BatchMode=yes',remote,'python3 - '+shlex.quote(W) +' '+shlex.quote(attempt)],input='''from pathlib import Path
import sys,json
p=Path(sys.argv[1])/'receipts'/sys.argv[2]
print(json.dumps({f.name:f.read_text() for f in p.iterdir() if f.is_file()}))
''',text=True,capture_output=True,check=True)
row=dict(status='target not yet established',module=module,attempt=attempt,source_sha256=sha,source_revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),LEAN_PATH=lp,command=command,exit=r.returncode,receipt=json.loads(receipt.stdout),scope_stdout=r.stdout,scope_stderr=r.stderr)
rows.append(row);record.write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({k:row[k] for k in ['module','attempt','source_sha256','exit']}))
print(r.stdout);print(r.stderr)
sys.exit(r.returncode)
