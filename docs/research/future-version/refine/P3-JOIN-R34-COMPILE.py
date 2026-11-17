from pathlib import Path
import subprocess,json,hashlib,os,sys
w=Path('/home/dombarker/project-offloads/future-version-20261111'); lane=w/'p0/parse'; src=lane/'r34-src'
n=sys.argv[1]; attempt=sys.argv[2]; revision=sys.argv[3]
path=str(lane/'objs')+':'+(w/'p0/lead/lean_path_verifier_bind.txt').read_text().strip()
if (w/'p0/HOLD').exists(): print('HOLD: no compile launched'); raise SystemExit(75)
s=src/(n+'.lean'); tmp=lane/'objs'/(n+'.olean.'+attempt)
cmd=['env','LEAN_PATH='+path,'/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false','-o',str(tmp),str(s)]
r=subprocess.run(['bash',str(w/'fv_slot.sh'),attempt,'180']+cmd,env=dict(os.environ,FV_CAP_G='8'),capture_output=True,text=True)
receipt=w/'receipts'/attempt
files={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()}
row=dict(attempt=attempt,target=str(s),source_revision=revision,sha256=hashlib.sha256(s.read_bytes()).hexdigest(),LEAN_PATH=path,command=cmd,exit=r.returncode,launcher_stdout=r.stdout,launcher_stderr=r.stderr,receipt_files=files)
f=lane/'r34-compiles.json'; previous=json.loads(f.read_text()) if f.exists() else []
f.write_text(json.dumps(previous+[row],indent=2)+'\n')
print(r.stdout,r.stderr,files.get('stdout.log'),files.get('stderr.log'),flush=True)
if not r.returncode:
 dest=lane/'objs'/(n+'.olean')
 if dest.exists():dest.replace(lane/'quarantine'/(n+'.olean.before-'+attempt))
 tmp.replace(dest)
