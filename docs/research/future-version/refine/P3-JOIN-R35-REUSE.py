"""Read-only dependency source/object identity check on the build host.
Run only after HOLD is absent. Writes its result under p0/parse.
"""
from pathlib import Path
import json,hashlib
lane=Path('/home/dombarker/project-offloads/future-version-20261111/p0/parse')
old=json.loads((lane/'r35-prior-reuse.json').read_text())
print(type(old['modules']).__name__)
# The authoritative shape is kept verbatim, and every stored absolute file
# and sha256 pair is rechecked rather than upgrading a historical measurement.
checks=[];errors=[]
def walk(o,context=''):
 if isinstance(o,dict):
  for key,value in o.items():
   if isinstance(value,str) and value.startswith('/home/dombarker/'):
    candidates=[key+'_sha256',key.replace('_path','')+'_sha256',key.replace('_file','')+'_sha256']
    # Common retained inventory keys: source/source_sha256 and object/object_sha256.
    expected=next((o[k] for k in candidates if isinstance(o.get(k),str) and len(o[k])==64),None)
    if expected:
     actual=hashlib.sha256(Path(value).read_bytes()).hexdigest() if Path(value).is_file() else 'MISSING'
     row=dict(file=value,expected_sha256=expected,actual_sha256=actual,match=actual==expected)
     checks.append(row)
     if not row['match']:errors.append(row)
   elif isinstance(value,(dict,list)):walk(value,context+'/'+key)
 elif isinstance(o,list):
  for v in o:walk(v,context)
walk(old)
prior_final=json.loads((lane/'r35-prior-final.json').read_text())
pinned=[]
for r in prior_final['final']:
 source=lane/'r34-src'/(r['module']+'.lean'); obj=lane/'objs'/(r['module']+'.olean')
 actual=hashlib.sha256(source.read_bytes()).hexdigest() if source.is_file() else 'MISSING'
 row=dict(module=r['module'],source=str(source),expected_source_sha256=r['sha256'],actual_source_sha256=actual,source_matches=actual==r['sha256'],historical_successful_attempt=r['successful_attempt'],object=str(obj),current_object_sha256=hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else 'MISSING',historical_object_sha256='not in R34 FINAL inventory; this is a current object fingerprint')
 pinned.append(row)
 if not row['source_matches'] or row['current_object_sha256']=='MISSING':errors.append(row)
result=dict(pinned_modules=pinned,scope='Read-only recheck of R34 dependency inventory, no recompilation',checks=checks,errors=errors)
(lane/'r35-reuse.json.new').write_text(json.dumps(result,indent=2)+'\n');(lane/'r35-reuse.json.new').replace(lane/'r35-reuse.json')
print(len(checks),'file hashes;',len(errors),'mismatches')
