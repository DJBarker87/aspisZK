from pathlib import Path
import subprocess,json,hashlib,re,time
lane=Path('/home/dombarker/project-offloads/future-version-20261111/p0/parse');src=lane/'r35-src';names=json.loads((lane/'r35-newfiles.json').read_text());pending=set(names)
hashes={n:hashlib.sha256((src/(n+'.lean')).read_bytes()).hexdigest() for n in names}
imports={n:re.findall(r'^import (\S+)',(src/(n+'.lean')).read_text(),re.M) for n in names}
sizes={n:(src/(n+'.lean')).stat().st_size for n in names}
latest={}
def refresh():
 latest.clear()
 rs=json.loads((lane/'r35-compiles.json').read_text()) if (lane/'r35-compiles.json').exists() else []
 for r in rs:
  if r['exit']==0:latest[Path(r['target']).stem]=r['sha256']
def clean(n):
 return (lane/'objs'/(n+'.olean')).exists() and latest.get(n)==hashes[n]
refresh()
failed=[];reused=[];done=[]
while pending:
 ready=[n for n in pending if all(d not in names or clean(d) for d in imports[n])]
 if not ready:break
 # Smallest data/shape sources before aggregation.
 ready.sort(key=lambda n:(sizes[n],n))
 n=ready[0];pending.remove(n)
 if clean(n):reused.append(n);continue
 attempt='P1-PARSE-r35-'+n+'-'+str(time.time_ns())
 print('START',n,flush=True)
 r=subprocess.run(['python3',str(lane/'r35-driver.py'),n,attempt,'a3d4dd47bdc0d82ea0c88b6cd68cd97a07bbaf1d'])
 (done if not r.returncode else failed).append(n)
 if not r.returncode:latest[n]=hashes[n]
 if r.returncode:break
 print('FINISH',n,r.returncode,flush=True)
summary=dict(done=done,failed=failed,blocked=sorted(pending),reused=reused)
(lane/'r35-dag-result.json.new').write_text(json.dumps(summary,indent=2)+'\n');(lane/'r35-dag-result.json.new').replace(lane/'r35-dag-result.json')
print(json.dumps(summary),flush=True)
