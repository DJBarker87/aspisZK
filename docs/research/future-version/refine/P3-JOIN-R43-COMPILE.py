from pathlib import Path
import subprocess,json,hashlib,os,sys,fcntl
w=Path('/home/dombarker/project-offloads/future-version-20261111'); lane=w/'p0/parse'; src=lane/'r43-x20-src'
if (lane/'r43-stop').exists(): print('Lane stop flag: no compile launched'); raise SystemExit(75)
lock=(lane/'r43-compile.lock').open('a')
fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
n=sys.argv[1]; attempt=sys.argv[2]; revision=sys.argv[3]
path=str(lane/'objs-x20')+':'+(w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_text().strip()
if (w/'p0/HOLD').exists(): print('HOLD: no compile launched'); raise SystemExit(75)
s=src/(n+'.lean'); tmp=lane/'objs-x20'/(n+'.olean.'+attempt)
revisions=lane/'r43-source-revisions.json'
assert revisions.exists(), 'Missing committed-source revision manifest'
known=json.loads(revisions.read_text()); source_hash=hashlib.sha256(s.read_bytes()).hexdigest()
assert source_hash in known, 'Source hash absent from committed-source manifest'
revision=known[source_hash]
cmd=['env','LEAN_PATH='+path,'/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false','-o',str(tmp),str(s)]
assert not (w/'p0/HOLD').exists(), 'HOLD appeared before launch'
r=subprocess.run(['bash',str(w/'fv_slot.sh'),attempt,'180']+cmd,env=dict(os.environ,FV_CAP_G='8'),capture_output=True,text=True)
receipt=w/'receipts'/attempt
files={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()}
row=dict(attempt=attempt,target=str(s),source_revision=revision,sha256=hashlib.sha256(s.read_bytes()).hexdigest(),LEAN_PATH=path,command=cmd,exit=r.returncode,launcher_stdout=r.stdout,launcher_stderr=r.stderr,receipt_files=files)
f=lane/'r43-x20-compiles.json'; previous=json.loads(f.read_text()) if f.exists() else []
record_tmp=lane/('r43-x20-compiles.'+attempt+'.json.new')
record_tmp.write_text(json.dumps(previous+[row],indent=2)+'\n')
record_tmp.replace(f)
print(r.stdout,r.stderr,files.get('stdout.log'),files.get('stderr.log'),flush=True)
if not r.returncode:
 dest=lane/'objs-x20'/(n+'.olean')
 if dest.exists():dest.replace(lane/'quarantine'/(n+'.olean.before-'+attempt))
 tmp.replace(dest)
sys.exit(r.returncode)
