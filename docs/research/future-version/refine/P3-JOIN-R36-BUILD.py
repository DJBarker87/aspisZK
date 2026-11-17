"""Serial X20 focused DAG driver. Reuse only exact source-matching successes.
Each compile rechecks HOLD and uses the committed capped per-module launcher.
"""
from pathlib import Path
import json,hashlib,re,subprocess,time
lane=Path('/home/dombarker/project-offloads/future-version-20261111/p0/parse');src=lane/'r36-x20-src'
manifest=json.loads((lane/'r36-build-manifest.json').read_text());pending={m['module']:m for m in manifest['modules']};done=[]
# Remove all valid cached predecessors before scheduling new targets.
old=json.loads((lane/'r36-x20-compiles.json').read_text())
for n,row in list(pending.items()):
 p=src/(n+'.lean');sha=hashlib.sha256(p.read_bytes()).hexdigest();assert sha==row['sha256']
 ok=[r for r in old if Path(r['target']).stem==n and r['sha256']==sha and r['exit']==0]
 obj=lane/'objs-x20'/(n+'.olean')
 if ok and obj.is_file():
  done.append(dict(module=n,sha256=sha,successful_attempt=ok[-1]['attempt'],object=str(obj),object_sha256=hashlib.sha256(obj.read_bytes()).hexdigest()))
  print('REUSE',n,ok[-1]['attempt'],flush=True);pending.pop(n)
while pending:
 candidates=[n for n in pending if not any(i in pending for i in pending[n]['imports'])]
 if not candidates:raise RuntimeError('Dependency cycle')
 n=candidates[0];row=pending[n];p=src/(n+'.lean');sha=hashlib.sha256(p.read_bytes()).hexdigest();assert sha==row['sha256']
 old=json.loads((lane/'r36-x20-compiles.json').read_text());ok=[r for r in old if Path(r['target']).stem==n and r['sha256']==sha and r['exit']==0]
 obj=lane/'objs-x20'/(n+'.olean')
 if ok and obj.is_file():
  attempt=ok[-1]['attempt'];print('REUSE',n,attempt,flush=True)
 else:
  while (lane.parent/'HOLD').exists():print('HOLD',flush=True);time.sleep(180)
  attempt='P1-PARSE-r36-'+n+'-'+str(time.time_ns())
  r=subprocess.run(['python3',str(lane/'P3-JOIN-R36-COMPILE.py'),n,attempt,manifest['source_revision']])
  if r.returncode:raise SystemExit(r.returncode)
 done.append(dict(module=n,sha256=sha,successful_attempt=attempt,object=str(obj),object_sha256=hashlib.sha256(obj.read_bytes()).hexdigest()))
 pending.pop(n)
 tmp=lane/'r36-dag-result.json.new';tmp.write_text(json.dumps(dict(done=done,pending=list(pending)),indent=2)+'\n');tmp.replace(lane/'r36-dag-result.json')
