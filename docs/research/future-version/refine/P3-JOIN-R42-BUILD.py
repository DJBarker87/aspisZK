"""Serial focused X20 compile driver; reuse matching clean committed bytes."""
from pathlib import Path
import subprocess,json,hashlib,sys,time
lane=Path('/home/dombarker/project-offloads/future-version-20261111/p0/parse')
revision=sys.argv[1]
for module in json.loads((lane/'r42-build-modules.json').read_text()):
 src=lane/'r42-x20-src'/(module+'.lean');sha=hashlib.sha256(src.read_bytes()).hexdigest()
 rows=json.loads((lane/'r42-x20-compiles.json').read_text())
 rs=[r for r in rows if Path(r['target']).stem==module and r['sha256']==sha and r['exit']==0 and 'sorryAx' not in json.dumps(r)]
 if rs and (lane/'objs-x20'/(module+'.olean')).exists():
  print('REUSE',module,rs[-1]['attempt'],flush=True);continue
 while (lane.parent/'HOLD').exists():
  print('HOLD; no compile launched',flush=True);time.sleep(180)
 if (lane/'r42-stop').exists():sys.exit(75)
 n=sum(Path(r['target']).stem==module for r in rows)+1
 attempt=f'PARSE-r42-final-{module}-{n}'
 print('START',module,attempt,flush=True)
 r=subprocess.run(['python3',str(lane/'r42-compile.py'),module,attempt,revision],capture_output=True,text=True)
 print(r.stdout[-2400:]+r.stderr[-1000:],flush=True)
 if r.returncode:sys.exit(r.returncode)
 print('DONE',module,flush=True)
print('COMPLETE',flush=True)
