#!/usr/bin/env python3
"""Status: target not yet established. Collect public artifacts, never program key files."""
import csv,gzip,hashlib,json,os,shutil,sys
from pathlib import Path
B=Path(sys.argv[1]).resolve();W=B.parent
assert B==Path('/home/dombarker/project-offloads/future-version-20261111/r2ib')
R=B/'results'
assert (B/'emission-followup.done').read_text().strip()=='0'
# Python bytecode is a compiler cache, never a key file. No task key is removed.
for folder in [B/'bin', B/'x7/bin']:
 for cache in sorted(folder.rglob('__pycache__'), key=lambda p: len(p.parts), reverse=True):
  assert not cache.is_symlink() and cache.is_relative_to(B)
  shutil.rmtree(cache)

def write(path,data):
 path.parent.mkdir(parents=True,exist_ok=True);tmp=path.with_name(path.name+'.new');tmp.write_bytes(data);tmp.replace(path)
def cp(src,dst):write(dst,src.read_bytes())
allowed={'env_exact.txt','cmd.txt','source_tree.sha256','source_files.sha256','lock.sha256','tool_version.txt','so.sha256','so.size'}
elfs=[]
for d in sorted((B/'out').iterdir()):
 for p in d.iterdir():
  if p.name in allowed:cp(p,R/'out'/d.name/p.name)
 for p in (d/'artifacts').glob('*.so'):
  raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest()
  write(R/'elfs'/(d.name+'.so.gz'),gzip.compress(raw,mtime=0))
  elfs.append(['Status: target not yet established',d.name,sha,str(p)])
with (R/'elf-hashes.tsv.new').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','label','sha256','path']);w.writerows(elfs)
(R/'elf-hashes.tsv.new').replace(R/'elf-hashes.tsv')
for d in sorted(B.glob('src-*')):
 if not d.is_dir():continue
 for n in ['FROZEN_COMMIT','FROZEN_TREE_SHA256','FROZEN_ARCHIVE_SHA256']:
  p=d/n
  if p.is_file():cp(p,R/'source-inputs'/d.name/n)
for p in sorted((W/'receipts').glob('R2IB-*')):
 if not (p/'exit').is_file():continue
 dest=R/'receipts'/p.name
 for q in p.iterdir():
  if q.is_file():cp(q,dest/q.name)
run=B/'x7/runs/d634ff96a62'
for program,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 for p in (run/program/'aeneas/raw'/ns).glob('*.lean'):cp(p,R/'emission-inputs/current'/program/p.name)
 p=run/program/'charon/out.llbc'
 write(R/'emission-llbc'/(program+'.llbc.gz'),gzip.compress(p.read_bytes(),mtime=0))
rows=[]
for folder in [B/'bin',B/'x7/bin']:
 for p in sorted(folder.rglob('*')):
  if p.is_file() and '__pycache__' not in p.parts:
   rows.append(['Status: target not yet established',str(p.relative_to(B)),hashlib.sha256(p.read_bytes()).hexdigest()])
with (R/'host-script-hashes.tsv.new').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','path','sha256']);w.writerows(rows)
(R/'host-script-hashes.tsv.new').replace(R/'host-script-hashes.tsv')
print('Status: target not yet established;',len(elfs),'ELFs collected as gzip files; private keys excluded; completed receipts and raw emission collected')
