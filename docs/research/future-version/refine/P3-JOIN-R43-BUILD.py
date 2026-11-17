"""Serial bounded compilation. Owner rule: accepted hashes are never rerun."""
from pathlib import Path
import json,subprocess,sys,hashlib
lane=Path('/home/dombarker/project-offloads/future-version-20261111/p0/parse')
revision=sys.argv[1]
mods=sys.argv[2:]
for m in mods:
 h=hashlib.sha256((lane/'r43-x20-src'/(m+'.lean')).read_bytes()).hexdigest()
 rows=json.loads((lane/'r43-x20-compiles.json').read_text())
 if any(r['sha256']==h and r['exit']==0 for r in rows):print('REUSE',m,h,flush=True);continue
 prefix='PARSE-r43-'+m.removeprefix('AspisPinnedProduct').lower()+'-'
 n=3
 while any(r['attempt']==prefix+str(n) for r in rows):n+=1
 attempt=prefix+str(n)
 r=subprocess.run(['python3',str(lane/'r43-compile.py'),m,attempt,revision],capture_output=True,text=True)
 (lane/(attempt+'.driver.log.new')).write_text(r.stdout+r.stderr)
 (lane/(attempt+'.driver.log.new')).replace(lane/(attempt+'.driver.log'))
 print(m,'exit',r.returncode,flush=True)
 if r.returncode:sys.exit(r.returncode)
