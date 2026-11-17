"""Fingerprint direct imports outside the new Round 36 source set on X20.
Unchanged transitive dependencies are reused from the accepted X20 rebuild.
"""
from pathlib import Path
import json,hashlib
w=Path('/home/dombarker/project-offloads/future-version-20261111');lane=w/'p0/parse'
path=str(lane/'objs-x20')+':'+(w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_text().strip()
roots=[Path(p) for p in path.split(':')];rows=json.loads((lane/'r36-reuse-input.json').read_text());errors=[]
for r in rows:
 rel=Path(r['module'].replace('.','/')+'.olean');copies=[p/rel for p in roots if (p/rel).is_file()]
 if not copies:errors.append(r);continue
 obj=copies[0];r['selected_object']=str(obj);r['object_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest();r['object_mtime_ns']=obj.stat().st_mtime_ns
 r['symlink']=obj.is_symlink()
 if r['symlink']:errors.append(r)
 if str(obj).startswith(str(lane/'objs-x20')+'/') and not r.get('accepted_round35_compile'):errors.append(r)
result=dict(scope='First-resolution fingerprints of unchanged direct imports outside Round 36. These objects were not recompiled here. Transitive closure reused from the accepted X20 environment and Round 35.',LEAN_PATH=path,modules=rows,errors=errors)
tmp=lane/'r36-reuse.json.new';tmp.write_text(json.dumps(result,indent=2)+'\n');tmp.replace(lane/'r36-reuse.json')
print(len(rows),'direct dependencies;',len(errors),'errors');assert not errors
