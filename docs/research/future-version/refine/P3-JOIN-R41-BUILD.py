"""Serial focused X20 driver; reuse an unchanged successful source hash."""
from pathlib import Path
import subprocess,json,hashlib,sys
lane=Path('/home/dombarker/project-offloads/future-version-20261111/p0/parse')
modules=json.loads((lane/'r41-modules.json').read_text())
revision=sys.argv[1]
for module in modules:
 src=lane/'r41-x20-src'/(module+'.lean')
 sha=hashlib.sha256(src.read_bytes()).hexdigest()
 rows=json.loads((lane/'r41-x20-compiles.json').read_text())
 accepted=[r for r in rows if Path(r['target']).stem==module and r['sha256']==sha and r['exit']==0 and 'sorryAx' not in json.dumps(r)]
 if accepted and (lane/'objs-x20'/(module+'.olean')).exists():
  print('REUSE',module,accepted[-1]['attempt'],flush=True);continue
 if (lane/'r41-stop').exists():print('STOP: no next compile',flush=True);sys.exit(75)
 count=sum(1 for r in rows if Path(r['target']).stem==module)+1
 attempt=f'PARSE-r41-final-{module}-{count}'
 print('START',module,attempt,flush=True)
 r=subprocess.run(['python3',str(lane/'r41-compile.py'),module,attempt,revision],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 print(r.stdout[-1800:],flush=True)
 if r.returncode:sys.exit(r.returncode)
 print('DONE',module,flush=True)
print('COMPLETE',len(modules),'targets',flush=True)
