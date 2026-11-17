"""Create hard-link-only unbound root, check provenance, stage committed replay."""
from pathlib import Path
import subprocess,json,hashlib,gzip
D=Path(__file__).resolve().parent
mods=['AspisDigGuard','AspisSemanticPublicFinding','AspisSemanticPublicEquation']
def git(*a):return subprocess.check_output(['git',*a]).decode()
plan={'revision':git('rev-parse','HEAD').strip(),'modules':[]}
base=json.loads(gzip.open(D.parent/'round5/landing-axioms-final.json.gz','rt').read())['declarations']
for m in mods:
 p='docs/research/future-version/lean/refine/'+m+'.lean';s=git('show','HEAD:'+p);h=hashlib.sha256(s.encode()).hexdigest()
 axioms={n:[r for r in rows if str(r.get('source_sha256') or '').split(' ')[0]==h] for n,rows in base.items()}
 axioms={n:r for n,r in axioms.items() if r}
 assert axioms,m
 plan['modules'].append(dict(module=m,path=p,source=s,source_sha256=h,landing_axioms=axioms))
remote=r'''
from pathlib import Path
import os,json,hashlib,stat,datetime
W=Path('/home/dombarker/project-offloads/future-version-20261111');L=W/'p0/rebuild-x20';D=L/'round11';D.mkdir(exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,a):p.write_text(json.dumps(a,indent=2)+'\n')
old=L/'round5/unbound/out';new=L/'final/unbound-out';new.mkdir(exist_ok=True)
files=[]
for p in sorted(old.rglob('*')):
 if p.is_dir() and not p.is_symlink():continue
 target=p.resolve(strict=True);assert target.is_file(),str(p)
 assert target.stat().st_dev==new.stat().st_dev,('DIFFERENT_FILESYSTEM',str(p),str(target))
 s=target.stat();files.append(dict(relative=str(p.relative_to(old)),symlink=p.is_symlink(),link_text=os.readlink(p) if p.is_symlink() else None,target=str(target),device=s.st_dev,inode=s.st_ino,size=s.st_size,sha256=sha(target)))
# All cross-filesystem checks precede the first hard link.
for r in files:
 p=new/r['relative'];p.parent.mkdir(parents=True,exist_ok=True);os.link(r['target'],p) if not p.exists() else None
 s=p.lstat();assert stat.S_ISREG(s.st_mode) and (s.st_dev,s.st_ino,s.st_size)==(r['device'],r['inode'],r['size']) and sha(p)==r['sha256']
paths=sorted((L/'round5/unbound').glob('lean_path_*.txt'));b=paths[0].read_bytes()
assert all(p.read_bytes()==b for p in paths)
assert hashlib.sha256(b).hexdigest()=='1b01752ec4b282649955d6475548f132d3cc182a026ed27c0366188dbfdb1453'
assert b.count(str(old).encode())==1
nb=b.replace(str(old).encode(),str(new).encode());fp=L/'final/lean_path_unbound.txt';assert not fp.exists() or fp.read_bytes()==nb;fp.with_suffix('.txt.new').write_bytes(nb);fp.with_suffix('.txt.new').rename(fp)
roots=[Path(p) for p in nb.decode().strip().split(':')];scans=[]
for root in roots:
 assert not root.exists() or root.is_dir(),str(root)
 for parent in [root,*root.parents]:assert not parent.is_symlink(),str(parent)
 count=0
 for cur,dirs,names in os.walk(root,followlinks=False):
  for name in dirs+names:
   p=Path(cur)/name;assert not p.is_symlink(),str(p);count+=1
 scans.append(dict(root=str(root),entries=count,symlinks=0,exists=root.exists()))
results=json.loads((L/'round5/results.json').read_text())['results'];resolution=[]
(D/'src').mkdir(exist_ok=True);(D/'out').mkdir(exist_ok=True)
for m in plan['modules']:
 name=m['module'];copies=[]
 for i,root in enumerate(roots):
  p=root/(name+'.olean')
  if p.is_file():
   h=sha(p);ev=[r for r in results if r['module']==name and r.get('object_sha256')==h and r.get('exit')==0 and r.get('receipt',{}).get('exit','').strip()=='0']
   assert ev and all(r['source_sha256']==m['source_sha256'] and sha(Path(r['source']))==m['source_sha256'] for r in ev)
   copies.append(dict(root_index=i,object=str(p),sha256=h,provenance=ev))
 assert len(copies)==1,(name,len(copies))
 resolution.append(dict(module=name,source_sha256=m['source_sha256'],copies=copies,shadowed_stale=[]))
 p=D/'src'/(name+'.lean');p.write_text(m['source']);assert sha(p)==m['source_sha256']
# Verify original names, symlink texts, inode, size and content again.
for r in files:
 p=old/r['relative'];s=p.stat();assert p.is_symlink()==r['symlink'] and (not r['symlink'] or os.readlink(p)==r['link_text'])
 assert (s.st_dev,s.st_ino,s.st_size)==(r['device'],r['inode'],r['size']) and sha(p)==r['sha256']
save(D/'plan.json',plan)
report=dict(revision=plan['revision'],created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),original=str(old),replacement=str(new),files=files,symlink_files=sum(r['symlink'] for r in files),regular_files=sum(not r['symlink'] for r in files),path_file=str(fp),path_content=nb.decode(),path_sha256=sha(fp),original_path_sha256=hashlib.sha256(b).hexdigest(),scans=scans,first_resolution=resolution,original_unchanged=True)
save(D/'preflight.json',report);print(json.dumps(report))
'''
p=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input='plan='+repr(plan)+'\n'+remote,text=True,capture_output=True)
assert p.returncode==0,p.stderr
report=json.loads(p.stdout);(D/'preflight.json').write_text(json.dumps(report,indent=2)+'\n');(D/'lean_path_unbound.txt').write_text(report['path_content'])
print(json.dumps({k:report[k] for k in ['revision','symlink_files','regular_files','path_sha256','original_unchanged']}))
