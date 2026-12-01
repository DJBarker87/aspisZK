#!/usr/bin/env python3
"""Compile the landing audit in the completed clean replay directory.

Run only after B/C and all focused targets are green. Archive every source in
MANIFEST-ADD-V1-66.tsv into the revision's tree first. Raw receipts stay on the host.
The replay label must be fresh; the object directory starts empty.
"""
import argparse, csv, hashlib, os, pathlib, re, shutil, subprocess, time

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
assert (R/'DONE').is_file(), 'delta replay must be green first'
assert len(list(csv.DictReader((R/'LEDGER.tsv').open(),delimiter='\t')))==len(rows)
assert all(r['exit']=='0' for r in csv.DictReader((R/'LEDGER.tsv').open(),delimiter='\t'))
audit=T/'evidence/v1close-20261130/lean/V1LandingAudit.lean'
digest=hashlib.sha256(audit.read_bytes()).hexdigest()
source=S/'V1LandingAudit.lean'
source.symlink_to(audit)
rows=[{'ordinal':'audit','module':'V1LandingAudit','source_path':'evidence/v1close-20261130/lean/V1LandingAudit.lean','sha256':digest}]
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

def reservations():
    total=0
    for mode in ([],['--user']):
        out=subprocess.check_output(['systemctl',*mode,'list-units','--type=scope','--state=running','--no-legend'],text=True)
        for line in out.splitlines():
            name=line.split()[0]
            if name.startswith(('session-','init.scope','docker-','machine-')):continue
            v=subprocess.check_output(['systemctl',*mode,'show','-p','MemoryMax','--value',name],text=True).strip()
            total += int(v) if v.isdecimal() else 8*1024**3
    return total

with (R/'AUDIT-LEDGER.tsv').open('x') as f:
    writer=csv.writer(f,delimiter='\t',lineterminator='\n')
    writer.writerow(['run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'])
    for r in rows:
        receipt=receipts/r['ordinal'];receipt.mkdir()
        # Wait without starting a Lean process until BOTH admission policies pass.
        # Preserve this exact object directory while other lanes release scopes.
        while True:
            with (receipt/'admission').open('a') as log:
                subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
            memtotal=int(re.search(r'MemTotal:\s+(\d+)',pathlib.Path('/proc/meminfo').read_text())[1])*1024
            reserved=reservations()
            free=shutil.disk_usage(W).free
            if reserved+6*1024**3 <= memtotal-12*1024**3 and free>=64*1024**3:
                break
            (receipt/'waiting').write_text(f'reserved={reserved}; free_disk={free}; no Lean launched\n')
            time.sleep(30)
        (receipt/'reservation').write_text(str(reserved)+'\n')
        rel=r['module'].replace('.','/');obj=O/(rel+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
        cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=5G','-p','MemoryMax=6G','-p','MemorySwapMax=0',
             '/usr/bin/time','-f','%e\t%M\t%W','-o',str(receipt/'time'),'timeout','-k','5s','600s',
             'lake','env','env','LEAN_PATH='+paths,'lean','--root='+str(S),'-j1','-M5000','-DElab.async=false',
             '-o',str(obj),str(S/(rel+'.lean'))]
        with (receipt/'output').open('w') as log:
            rc=subprocess.run(cmd,cwd=LIB,env=env,stdout=log,stderr=subprocess.STDOUT).returncode
        stats=(receipt/'time').read_text().strip().splitlines()[-1].split('\t')
        writer.writerow([a.label,r['source_path'],rc,*stats,a.revision,r['sha256']]);f.flush()
        (receipt/'exit').write_text(str(rc)+'\n')
        if rc:raise RuntimeError('target failed; isolate before retry: '+r['module'])
(R/'AUDIT-DONE').write_text('complete\n')
