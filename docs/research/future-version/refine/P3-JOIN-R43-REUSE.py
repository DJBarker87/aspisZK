"""Resolve unchanged direct imports to their accepted X20 source receipts.
This reads object/source hashes only; it launches no compilation.
"""
from pathlib import Path
import subprocess,json,re,hashlib,gzip
rec=Path(__file__).resolve().parent;root=rec.parent/'lean/refine'
mods=json.loads((rec/'P3-JOIN-R43-ALL-MODULES.json').read_text())
deps=sorted({a for m in mods for a in re.findall(r'^import (\S+)',(root/(m+'.lean')).read_text(),re.M)}-set(mods))
finals=[]
for f in sorted(rec.glob('P3-JOIN-R*-FINAL.json')):
 try:rs=json.loads(f.read_text())
 except:continue
 if isinstance(rs,dict):rs=rs.get('final',[])
 if isinstance(rs,list):finals.extend((f.name,r) for r in rs if isinstance(r,dict))
rows=[]
for m in deps:
 f=root/(m+'.lean')
 sha=hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None
 matches=[(p,r) for p,r in finals if r.get('module')==m and r.get('sha256')==sha and r.get('exit')==0]
 if not matches:
  receipt=rec/'rebuild-x20/round6/replay-receipts.json.gz'
  shared=json.loads(gzip.decompress(receipt.read_bytes()))
  found=[]
  def walk(o):
   if isinstance(o,dict):
    if o.get('module')==m and o.get('universe')=='bound' and o.get('status')=='reused':found.append(o);return
    for v in o.values():walk(v)
   elif isinstance(o,list):
    for v in o:walk(v)
  walk(shared);assert len(found)==1,(m,len(found))
  r=found[0]
  data=subprocess.check_output(['git','show','HEAD:'+r['path']])
  assert hashlib.sha256(data).hexdigest()==r['source_sha256']
  rows.append(dict(module=m,kind='unchanged X20 shared model import; accepted recursive-key inode reference',
    receipt_record='rebuild-x20/round6/replay-receipts.json.gz',sha256=r['source_sha256'],file=r['path'],
    source_revision=r['source_revision'],prior_source_revision=r['prior_source_revision'],
    recursive_key=r['key'],accepted_object_sha256=r['object_sha256']));continue
 sha=hashlib.sha256(f.read_bytes()).hexdigest()
 matches=[(p,r) for p,r in finals if r.get('module')==m and r.get('sha256')==sha and r.get('exit')==0]
 assert matches,m
 file,r=matches[-1]
 rows.append(dict(module=m,file=str(f.relative_to(rec.parents[3])),sha256=sha,receipt_record=file,
  successful_attempt=r['successful_attempt'],source_revision=r.get('source_revision','see accepted compile record'),LEAN_PATH=r['LEAN_PATH'],exit=0))
w='/home/dombarker/project-offloads/future-version-20261111';lane=w+'/p0/parse'
remote='''import json,hashlib
from pathlib import Path
w=Path("'''+w+'''");lane=w/'p0/parse'
path=str(lane/'objs-x20')+':'+(w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_text().strip()
mods='''+repr(deps)+'''
rows=[]
for m in mods:
 ps=[Path(d)/(m.replace('.','/')+'.olean') for d in path.split(':')]
 p=next(p for p in ps if p.exists())
 rows.append(dict(module=m,object=str(p),object_sha256=hashlib.sha256(p.read_bytes()).hexdigest()))
print(json.dumps(dict(LEAN_PATH=path,objects=rows)))
'''
info=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=remote,text=True))
objects={r['module']:r for r in info['objects']}
for r in rows:
 r.update(objects[r['module']])
 if 'accepted_object_sha256' in r:assert r['accepted_object_sha256']==r['object_sha256']
(rec/'P3-JOIN-R43-REUSE.json').write_text(json.dumps(dict(policy='Owner rule: unchanged source bytes use accepted receipts; no compile reruns.',LEAN_PATH=info['LEAN_PATH'],direct_imports=rows),indent=2)+'\n')
print(len(rows),'unchanged direct imports resolved')
