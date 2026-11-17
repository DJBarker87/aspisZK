"""Check first-resolution identities of direct dependencies in the X20 path.
The input contains committed-source hashes and X20 round-10 object provenance.
No retired overlay or dependency build is used. Output stays in the lane.
"""
from pathlib import Path
import json,hashlib,re
w=Path('/home/dombarker/project-offloads/future-version-20261111');lane=w/'p0/parse'
path=str(lane/'objs-x20')+':'+(w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_text().strip()
roots=[Path(p) for p in path.split(':')]
rows=json.loads((lane/'r35-x20-dependencies.json').read_text());errors=[]
for r in rows:
 rel=Path(r['module'].replace('.','/')+'.olean')
 copies=[p/rel for p in roots if (p/rel).is_file()]
 r['selected_object']=str(copies[0]) if copies else None
 r['current_object_sha256']=hashlib.sha256(copies[0].read_bytes()).hexdigest() if copies else None
 if not copies or ('object' in r and (r['selected_object']!=r['object'] or r['current_object_sha256']!=r['object_sha256'])):errors.append(r)
 r['symlink']=bool(copies and copies[0].is_symlink())
 if r['symlink']:errors.append(r)
result=dict(scope='First-resolution direct import object checks; unchanged dependency closure reused from accepted X20 rebuild. No dependency recompilation.',LEAN_PATH=path,modules=rows,errors=errors)
f=lane/'r35-x20-reuse.json';tmp=f.with_suffix('.json.new');tmp.write_text(json.dumps(result,indent=2)+'\n');tmp.replace(f)
print(len(rows),'direct import checks;',len(errors),'errors')
assert not errors
