#!/usr/bin/env python3
"""Final source replay, one capped scope at a time, published selection objects only.

Run only after B/C and all focused targets are green. Archive every source in
MANIFEST-ADD-V1-66.tsv into the revision's tree first. Raw receipts stay on the host.
The replay label must be fresh; the object directory starts empty.
"""
import argparse, csv, hashlib, os, pathlib, re, shutil, subprocess, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

p=argparse.ArgumentParser()
p.add_argument('revision');p.add_argument('label');p.add_argument('--check-only',action='store_true')
p.add_argument('--compile-budget',type=int,default=0,help='Explicitly authorized replay module budget; required for a build')
a=p.parse_args()
assert re.fullmatch('[0-9a-f]{11,40}',a.revision)
assert re.fullmatch('[a-zA-Z0-9_-]+',a.label)
H=pathlib.Path.home(); W=H/'project-offloads/codex-pv-v1close'
T=W/a.revision/'tree'; E=T/'evidence/v1close-20261130'
rows=list(csv.DictReader((E/'MANIFEST-ADD-V1-66.tsv').open(),delimiter='\t'))
assert len({r['module'] for r in rows})==len(rows)
assert len({r['source_path'] for r in rows})==len(rows)
for r in rows:
    assert hashlib.sha256((T/r['source_path']).read_bytes()).hexdigest()==r['sha256'],r['module']
if a.check_only:
    print('All manifest sources present and hash-matched:',len(rows));raise SystemExit(0)
if a.compile_budget < len(rows):
    raise RuntimeError(f'replay requires {len(rows)} compilations; authorized replay budget is {a.compile_budget}')
R=W/('clean-'+a.label)
O=R/'objects'; S=R/'src'; receipts=R/'receipts'
assert R.is_dir() and O.is_dir() and not any(O.iterdir())
assert (R/'LEDGER.tsv').stat().st_size == 0 and not (R/'DONE').exists()
for r in rows:
    dest=S/(r['module'].replace('.','/')+'.lean');dest.parent.mkdir(parents=True,exist_ok=True)
    
    if dest.is_symlink(): assert dest.resolve() == (T/r['source_path']).resolve()
    else: dest.symlink_to(T/r['source_path'])
LIB=H/'project-offloads/future-version-20261111/x3/aeneas-src/backends/lean'
selected=H/'project-offloads/unified-20261126/objects'
assert selected.is_dir()
for r in rows:
    assert not (selected/(r['module'].replace('.','/')+'.olean')).exists(), ('added module in selection objects',r['module'])
external=[LIB/'.lake/packages'/pkg/'.lake/build/lib/lean' for pkg in
          ('Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib')]
external=[x for x in external if x.is_dir()]+[H/'project-offloads/future-version-20261111/x20/aeneas-objs']
# Reject any external object root that could silently supply a project module.
for r in rows:
    rel=r['module'].replace('.','/')+'.olean'
    assert not any((d/rel).exists() for d in external),('project module in external root',r['module'])
env=dict(os.environ,PATH=str(H/'.elan/bin')+':'+os.environ['PATH'],
         ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0-rc2',STREAMB_CAP_G='6')
paths=os.pathsep.join(map(str,[O,selected,*external]))

def imports(text):
    comment=0
    for line in text.splitlines():
        t=line.strip()
        if comment:
            comment+=t.count('/-')-t.count('-/'); continue
        if t.startswith('/-'):
            comment=t.count('/-')-t.count('-/'); continue
        if not t or t.startswith('--') or t in ('module','prelude'): continue
        m=re.match(r'(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)',t)
        if not m: break
        yield m[1]

byname={r['module']:r for r in rows}
deps={r['module']:set(imports((T/r['source_path']).read_text())) & byname.keys() for r in rows}
for r in rows:
    assert all(int(byname[d]['ordinal']) < int(r['ordinal']) for d in deps[r['module']]), r['module']

def compile_one(r):
    receipt=receipts/('parallel-'+r['ordinal']); receipt.mkdir()
    while shutil.disk_usage(W).free < 64*1024**3:
        (receipt/'waiting').write_text('free disk below 64 GiB; no Lean launched\n'); time.sleep(30)
    with (receipt/'admission').open('w') as log:
        subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    rel=r['module'].replace('.','/'); obj=O/(rel+'.olean'); obj.parent.mkdir(parents=True,exist_ok=True)
    cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=5G','-p','MemoryMax=6G','-p','MemorySwapMax=0',
         '/usr/bin/time','-f','%e\t%M\t%W','-o',str(receipt/'time'),'timeout','-k','5s','600s',
         'lake','env','env','LEAN_PATH='+paths,'lean','--root='+str(S),'-j1','-M5000','-DElab.async=false',
         '-o',str(obj),str(S/(rel+'.lean'))]
    with (receipt/'output').open('w') as log:
        rc=subprocess.run(cmd,cwd=LIB,env=env,stdout=log,stderr=subprocess.STDOUT).returncode
    stats=(receipt/'time').read_text().strip().splitlines()[-1].split('\t')
    (receipt/'exit').write_text(str(rc)+'\n')
    return [a.label,r['source_path'],rc,*stats,a.revision,r['sha256']]

pending={r['module'] for r in rows}; done=set(); running={}; failed=False
with (R/'LEDGER.tsv').open('w') as f, ThreadPoolExecutor(max_workers=3) as pool:
    writer=csv.writer(f,delimiter='\t',lineterminator='\n')
    writer.writerow(['run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256']); f.flush()
    while pending or running:
        for r in rows:
            m=r['module']
            if not failed and len(running)<3 and m in pending and deps[m] <= done:
                pending.remove(m); running[pool.submit(compile_one,r)]=m
        if not running:
            if pending and not failed: raise RuntimeError('dependency deadlock')
            break
        completed,_=wait(running,return_when=FIRST_COMPLETED)
        for future in completed:
            m=running.pop(future)
            try: result=future.result()
            except Exception as e:
                (R/'FAILED').write_text(m+': '+repr(e)+'\n'); failed=True; continue
            writer.writerow(result); f.flush()
            if result[2]:
                (R/'FAILED').write_text(m+': exit '+str(result[2])+'\n'); failed=True
            else: done.add(m)
if failed: raise SystemExit(1)
assert len(done)==len(rows)
(R/'DONE').write_text('complete\n')
