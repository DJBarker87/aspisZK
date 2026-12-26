"""Emit the tested Rust source overlay from Git into a new directory."""
from pathlib import Path
import os, sys, subprocess, shutil, hashlib
here=Path(__file__).resolve().parent
rev='43efee80665356da7e07ca4cbb9617f7f1f01cbc'
q=sys.argv[1]
mixed=len(sys.argv)>3 and sys.argv[3]=='mixed'
if mixed and q!='25': raise ValueError('mixed schedule requires 25 queries')
if q not in ('24','25'):
    raise ValueError('expected 24 or 25')
out=Path(sys.argv[2]).resolve()
out.mkdir()
src=out/'src'
work=out/'work'
work.mkdir()
files=['crates/aspis-core/src/r0/'+s+'.rs' for s in ['mod','domain']]
files+=['crates/aspis-core/src/r0_transcript.rs','programs/r1-cost-probe/src/lib.rs']
probe='crates/aspis-r1-cost-probe/src/'
files+=[probe+s+'.rs' for s in 'candidate compact fast_domain multiproof one_tx prover r1_semantic transcript verifier'.split()]
for path in files:
    p=src/path
    p.parent.mkdir(exist_ok=True,parents=True)
    p.write_bytes(subprocess.check_output(['git','show',rev+':'+path],cwd=here))
for name in 'mix.py parent4.py shared_sort.py finalscan.py q.py opt.py oct.py oct.rs width.py kernel.py hot.py scan_opt.py'.split():
    shutil.copy(here/name,work/name)
os.environ['PROBE_SOURCE']=str(src)
def run(*args):
    subprocess.run([sys.executable,*args],cwd=work,check=True)
def backup(path,name):
    shutil.copy(work/path,work/name)
shutil.copytree(src,work,dirs_exist_ok=True)
run('q.py',q)
run('opt.py')
if mixed: run('mix.py','22222333')
else: run('oct.py',q)
backup(probe+'one_tx.rs','oct.orig')
backup(probe+'candidate.rs','candidate.orig')
backup(probe+'r1_semantic.rs','sem.orig')
backup('programs/r1-cost-probe/src/lib.rs','lib.orig')
run('width.py','fast8')
if mixed:
    run('hot.py','contiguous','mix')
    backup(probe+'one_tx.rs','mixed.orig')
    run('shared_sort.py')
else: run('hot.py','contiguous')
for path in files:
    data=(work/path).read_bytes()
    if data!=(src/path).read_bytes():
        dest=out/'overlay'/path
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data)
        print(hashlib.sha256(data).hexdigest(),path,sep='  ')
