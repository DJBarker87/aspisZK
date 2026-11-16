#!/usr/bin/env python3
"""Host-only focused compile, one capped scope; HOLD is checked at launch."""
import pathlib,subprocess,os,sys,json,time,hashlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111'); L=W/'p0/bind'
m=sys.argv[1]; p=L/'src'/ (m.replace('.','/')+'.lean')
if (W/'p0/HOLD').exists(): sys.exit('HOLD: no compile launched')
a='R-BIND-'+m.replace('.','_')+'-'+str(time.time_ns())
cmd=[str(pathlib.Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'),'-j1','-M7000','-DElab.async=false','-R',str(L/'src'),'-o',str(L/'objs'/(m.replace('.','/')+'.olean')),str(p)]
(L/'objs'/m.replace('.','/')).parent.mkdir(parents=True,exist_ok=True)
base=(W/'p0/lead/lean_path_verifier.txt').read_text().strip()
env=dict(os.environ,LEAN_PATH=(base if '--baseline' in sys.argv else str(L/'objs')+':'+base),FV_CAP_G='8')
r=subprocess.run(['bash',str(W/'fv_slot.sh'),a,'600']+cmd,env=env)
rec=dict(module=m,attempt=a,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),command=cmd,exit=r.returncode,LEAN_PATH=env['LEAN_PATH'])
with (L/'records/compiles.jsonl').open('a') as f:f.write(json.dumps(rec)+'\n')
print((W/'receipts'/a/'stdout.log').read_text());sys.exit(r.returncode)
