"""Focused X21 compilation; unique snapshots, capped scope, no gate replays."""
from pathlib import Path
import base64, hashlib, json, shlex, subprocess, sys, time
B=Path('docs/research/future-version'); W='/home/dombarker/project-offloads/future-version-20261111'
f=B/'lean/refine'/sys.argv[1]
ledger=B/'refine/STATE-RAW-ROUND13-COMPILES.json'
source_hash=hashlib.sha256(f.read_bytes()).hexdigest()
if ledger.exists() and any(c['target']==f.name and c['source_sha256']==source_hash for c in json.loads(ledger.read_text())):
    sys.exit('Refusing an unchanged-source compile; cite the existing receipt.')
attempt='STATE-RAW-r13-'+f.stem+'-'+str(time.time_ns())
q={'W':W,'attempt':attempt,'name':f.name,'source':base64.b64encode(f.read_bytes()).decode(),
   'base_path':(B/'env/x21/lean_path_joint.txt').read_text().strip()}
remote='''import base64,json,pathlib,subprocess,sys,os
q=json.load(sys.stdin); w=q['W']; lane=pathlib.Path(w+'/p0/sraw'); a=q['attempt']; d=lane/'round13'/a; d.mkdir(parents=True)
f=d/q['name']; f.write_bytes(base64.b64decode(q['source']))
overlay=lane/'objs-x21'; overlay.mkdir(exist_ok=True)
gap=overlay/'AspisStateRawOccurrenceGap3.olean'
if not gap.exists(): gap.symlink_to(lane/'round3/02/gap.olean')
path=':'.join([w+'/state-rekey/objs-x21',w+'/p0/rekey/objs-x21',w+'/p0/vault/objs-x21',w+'/p0/vcons/objs-x21',str(overlay),q['base_path']])
if pathlib.Path(w+'/p0/HOLD').exists(): print('HOLD: no compile launched'); sys.exit(75)
cmd=['bash',w+'/fv_slot.sh',a,'60','env','LEAN_PATH='+path,'/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false','-R',str(d),'-o',str(d/(f.stem+'.olean')),str(f)]
p=subprocess.run(cmd,env={**os.environ,'FV_CAP_G':'8'},text=True,capture_output=True)
print(p.stdout,p.stderr)
r=pathlib.Path(w+'/receipts/'+a)
result={'attempt':a,'source_sha256':__import__('hashlib').sha256(f.read_bytes()).hexdigest(),'source_snapshot':f.read_text(),'receipt':{p.name:p.read_text() for p in r.iterdir() if p.is_file()},'exit':p.returncode,'LEAN_PATH':path,'target':q['name'],'source_revision':None,'HOLD':'absent immediately before launch','cap_GiB':8}
if p.returncode==0:
 dest=overlay/(f.stem+'.olean')
 tmp=overlay/(f.stem+'.olean.next')
 tmp.symlink_to(d/(f.stem+'.olean'))
 if dest.exists() or dest.is_symlink(): dest.rename(lane/'quarantine'/(f.stem+'-'+a+'.olean'))
 tmp.rename(dest)
print('RESULT_JSON='+json.dumps(result))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -c '+shlex.quote(remote)],input=json.dumps(q),text=True,capture_output=True)
if 'RESULT_JSON=' not in r.stdout:
 print(r.stdout,r.stderr);sys.exit(r.returncode or 1)
log,data=r.stdout.split('RESULT_JSON=',1); print(log)
c=json.loads(data);c['source_revision']=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
p=B/'refine/STATE-RAW-ROUND13-COMPILES.json'
all=json.loads(p.read_text()) if p.exists() else [];all.append(c);p.write_text(json.dumps(all,indent=2)+'\n')
print(c['receipt']['stdout.log'][:9000] if c['exit'] else 'Clean compile; complete statements and axioms retained in COMPILES.json.'); print(c['receipt']['stderr.log'][:2000]); print('attempt',attempt)
sys.exit(c['exit'])
