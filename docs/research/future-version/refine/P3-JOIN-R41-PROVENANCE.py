"""Fingerprint unchanged direct imports and cite existing X20 receipts."""
from pathlib import Path
import json,re,subprocess,hashlib
base=Path('docs/research/future-version');root=base/'lean/refine';rec=base/'refine'
mb=subprocess.check_output(['git','merge-base','HEAD','origin/future-version'],text=True).strip()
new=[Path(x) for x in subprocess.check_output(['git','diff','--diff-filter=AM','--name-only',mb,'HEAD','--','*.lean'],text=True).splitlines()]
newnames={x.stem for x in new}
old=sorted({i for f in new for i in re.findall(r'^import (\S+)',f.read_text(),re.M)}-newnames)
code='''from pathlib import Path
import json,hashlib
w=Path('/home/dombarker/project-offloads/future-version-20261111')
lane=w/'p0/parse'
path=str(lane/'objs-x20')+':'+(w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_text().strip()
roots=path.split(':')+['/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/lib/lean']
out=[]
for n in NAMES:
 hits=[Path(p)/(n.replace('.','/')+'.olean') for p in roots if (Path(p)/(n.replace('.','/')+'.olean')).exists()]
 assert hits,n
 f=hits[0];out.append(dict(module=n,first_resolution=str(f),object_sha256=hashlib.sha256(f.read_bytes()).hexdigest()))
emissions={}
for program,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 for name in ['Funs','Types']:
  f=w/'x7/runs/cand-ad4956469732'/program/'aeneas/raw'/ns/(name+'.lean')
  emissions[str(f)]=hashlib.sha256(f.read_bytes()).hexdigest()
env=dict(LEAN_PATH=path,path_file_sha256=hashlib.sha256((w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_bytes()).hexdigest(),pinned_emissions=emissions)
print(json.dumps(dict(imports=out,environment=env)))
'''.replace('NAMES',repr(old))
r=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=code,text=True))
prior=[]
for f in sorted(rec.glob('P3-JOIN-R*-COMPILES.json')):
 if 'R41' in f.name:continue
 try:a=json.loads(f.read_text())
 except Exception:continue
 if isinstance(a,list):
  prior.extend((f,x) for x in a if isinstance(x,dict))
for row in r['imports']:
 f=root/(row['module'].replace('.','/')+'.lean')
 row['local_source_sha256']=hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None
 if f.exists():
  row['accepted_matching_source_compiles']=[dict(record=str(p),attempt=x.get('attempt'),source_revision=x.get('source_revision')) for p,x in prior if x.get('sha256')==row['local_source_sha256'] and str(x.get('exit'))=='0' and 'sorryAx' not in json.dumps(x)]
  if '/p0/parse/objs-x20/' in row['first_resolution']:assert row['accepted_matching_source_compiles'],row
(rec/'P3-JOIN-R41-REUSE.json').write_text(json.dumps(r['imports'],indent=2)+'\n')
(rec/'P3-JOIN-R41-ENV.json').write_text(json.dumps(r['environment'],indent=2)+'\n')
print('Fingerprint/reuse only:',len(old),'unchanged imports; no compiles')
