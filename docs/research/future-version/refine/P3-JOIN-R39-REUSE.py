"""Fingerprint unchanged direct imports selected by the X20 path; no compiles."""
from pathlib import Path
import json,hashlib
w=Path('/home/dombarker/project-offloads/future-version-20261111');lane=w/'p0/parse'
path=str(lane/'objs-x20')+':'+(w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_text().strip()
roots=[Path(p) for p in path.split(':')];rows=json.loads((lane/'r39-reuse-input.json').read_text());errors=[]
for r in rows:
 rel=Path(r['module'].replace('.','/')+'.olean');copies=[p/rel for p in roots if (p/rel).is_file()]
 if not copies:errors.append(r);continue
 obj=copies[0];r['selected_object']=str(obj);r['object_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest();r['object_mtime_ns']=obj.stat().st_mtime_ns;r['symlink']=obj.is_symlink()
 if r['symlink']:errors.append(r)
 if str(obj).startswith(str(lane/'objs-x20')+'/') and not r.get('accepted_X20_compile'):errors.append(r)
result=dict(scope='Unchanged direct import objects reused by first resolution on X20. Overlay entries have hash-matching accepted Round 35/36/37/38 source provenance; other objects are reused from the accepted X20 rebuild roots. No full release rebuild.',LEAN_PATH=path,modules=rows,errors=errors)
f=lane/'r39-reuse.json.new';f.write_text(json.dumps(result,indent=2)+'\n');f.replace(lane/'r39-reuse.json');print(len(rows),'imports;',len(errors),'errors');assert not errors
