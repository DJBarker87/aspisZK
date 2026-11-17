"""Read-only X20 environment, reused direct-import and scope fingerprinting."""
from pathlib import Path
import json,subprocess,hashlib,re
rec=Path('docs/research/future-version/refine');out=Path('docs/research/future-version/lean/refine')
mods=json.loads((rec/'P3-JOIN-R40-MODULES.json').read_text())
imports=sorted({m for n in mods for m in re.findall(r'^import (\S+)',(out/(n+'.lean')).read_text(),re.M)}-set(mods))
local={m:hashlib.sha256((out/(m+'.lean')).read_bytes()).hexdigest() for m in imports if (out/(m+'.lean')).exists()}
code='''from pathlib import Path
import json,hashlib,datetime,subprocess
w=Path('/home/dombarker/project-offloads/future-version-20261111');lane=w/'p0/parse'
f=w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
roots=[lane/'objs-x20']+[Path(p) for p in f.read_text().strip().split(':')]
result=dict(environment=dict(path_file=str(f),path_sha256=hashlib.sha256(f.read_bytes()).hexdigest(),LEAN_PATH=':'.join(map(str,roots)),HOLD=(w/'p0/HOLD').exists()),imports=[],scopes=[])
for m in IMPORTS:
 paths=[p/(m.replace('.','/')+'.olean') for p in roots if (p/(m.replace('.','/')+'.olean')).exists()]
 assert paths,m
 p=paths[0];result['imports'].append(dict(module=m,first_resolution=str(p),object_sha256=hashlib.sha256(p.read_bytes()).hexdigest()))
for program,stem,expected in [('verifier','Funs','7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3'),('verifier','Types','83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40'),('pool','Funs','af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13'),('pool','Types','dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35')]:
 p=w/'x7/runs/cand-ad4956469732'/program/'aeneas/raw'/('AspisX1' if program=='verifier' else 'AspisX2')/(stem+'.lean')
 h=hashlib.sha256(p.read_bytes()).hexdigest();assert h==expected
 result['environment'].setdefault('pinned_hashes',[]).append(dict(path=str(p),sha256=h))
for row in json.loads((lane/'r40-x20-compiles.json').read_text()):
 p=w/'receipts'/row['attempt'];a=(p/'limits.txt').stat().st_mtime_ns;b=(p/'exit').stat().st_mtime_ns
 birth=int(subprocess.check_output(['stat','-c','%W',str(p)],text=True).strip())
 scope_start=float((p/'scope_wall').read_text().split()[0])
 result['scopes'].append(dict(attempt=row['attempt'],queue_wait_seconds=max(0,scope_start-birth) if birth>0 else None,start_ns=a,end_ns=b,limits=(p/'limits.txt').read_text(),admission=(p/'admission.log').read_text(),memory_events=(p/'memory_events').read_text()))
result['scopes'].sort(key=lambda r:r['start_ns'])
result['overlaps']=[(a['attempt'],b['attempt']) for a,b in zip(result['scopes'],result['scopes'][1:]) if a['end_ns']>b['start_ns']]
print(json.dumps(result))
'''.replace('IMPORTS',repr(imports))
r=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=code.encode()))
for row in r['imports']:
 m=row['module'];h=local.get(m);row['local_source_sha256']=h
 if h and '/parse/objs-x20/' in row['first_resolution']:
  hits=[]
  for p in rec.glob('P3-JOIN-R*-COMPILES.json'):
   for a in json.loads(p.read_text()):
    if a.get('sha256')==h and a.get('exit')==0 and 'sorryAx' not in json.dumps(a) and 'objs-x20' in a.get('LEAN_PATH',''):hits.append(dict(record=str(p),attempt=a['attempt'],source_revision=a['source_revision']))
  assert hits,(m,h)
  row['accepted_matching_source_compiles']=hits
assert not r['overlaps'],r['overlaps']
for name,data in [('ENV',r['environment']),('REUSE',r['imports']),('RESOURCE',dict(interval_basis='limits.txt and exit receipt mtimes',scopes=r['scopes'],overlaps=r['overlaps']))]:
 (rec/('P3-JOIN-R40-'+name+'.json')).write_text(json.dumps(data,indent=2)+'\n')
print(len(imports),'reused direct imports;',len(r['scopes']),'serial scopes')
