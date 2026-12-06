#!/usr/bin/env python3
"""Clean replay on the host: every module of ORDER-ADD-SAT-66.tsv into a NEW EMPTY object
directory; search path = that directory + the non-lane object directories only (this lane's
earlier output directory is NOT on the path). Up to three independent compiles at a time.
Raw output stays on the host; usage: clean_replay.py REV LABEL [SKIP_FAILED_DEPENDANTS]"""
import csv, hashlib, os, pathlib, re, shutil, subprocess, sys, threading, time
H=pathlib.Path.home()
W=H/'project-offloads/satisfier-20261127'
revision,label=sys.argv[1:3]
T=W/revision/'tree'; E=T/'evidence/satisfier-20261127'
RC=W/'clean-replay'/label; RC.mkdir(parents=True)
objects=RC/'objects'; objects.mkdir()
assert not any(objects.iterdir())
LIB=H/'project-offloads/future-version-20261111/x3/aeneas-src/backends/lean'
env=dict(os.environ,PATH=str(H/'.elan/bin')+':'+os.environ['PATH'],ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0-rc2',STREAMB_CAP_G='6')
R=H/'project-offloads/rootswitch'
paths=[objects,H/'project-offloads/clean-20261126/objects',H/'project-offloads/p4carry-20261126-b/objects',H/'project-offloads/epschk66-20261126/objects',R/'objects-emission',R/'objects',H/'project-offloads/codex-pv-unify-20261125/objects',H/'project-offloads/codex-pv-unify-cert-20261125/objects']
paths += [q for p in ('Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib') if (q := LIB/'.lake/packages'/p/'.lake/build/lib/lean').is_dir()]
paths += [H/'project-offloads/future-version-20261111/x20/aeneas-objs']
assert W/'objects' not in paths
(RC/'path.txt').write_text('\n'.join(str(p.relative_to(H)) if p!=objects else 'CLEAN-OBJECTS' for p in paths)+'\n')
order=[l.split('\t')[1] for l in (E/'ORDER-ADD-SAT-66.tsv').read_text().splitlines()[1:]]
mods=set(order)
def imps(m):
 out=[]
 for line in (E/'lean'/(m+'.lean')).read_text().splitlines():
  s=line.split('--')[0].strip()
  r=re.match(r'import\s+(.+)$',s)
  if r: out+= [x for x in r[1].split() if x in mods]
  elif s and not s.startswith(('/-','-/','*','module','prelude')): break
 return out
deps={m:imps(m) for m in order}
status={}; lock=threading.Lock(); rows=[]
def run(m):
 d=RC/m; d.mkdir()
 try:
  if shutil.disk_usage(W).free < 64*1024**3: raise RuntimeError('free disk below 64 GiB')
  subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,check=True,stdout=(d/'admission').open('w'),stderr=subprocess.STDOUT)
  src=E/'lean'/(m+'.lean'); dig=hashlib.sha256(src.read_bytes()).hexdigest()
  cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=5G','-p','MemoryMax=6G','-p','MemorySwapMax=0','/usr/bin/time','-f','%e\t%M\t%W','-o',str(d/'time'),'timeout','-k','5s','600s','lake','env','env','LEAN_PATH='+os.pathsep.join(map(str,paths)),'lean','--root='+str(E/'lean'),'-j1','-M5000','-DElab.async=false','-o',str(objects/(m+'.olean')),str(src)]
  with (d/'output').open('w') as f: rc=subprocess.run(cmd,cwd=LIB,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
  st=(d/'time').read_text().strip().splitlines()[-1].split('\t')
  with lock: rows.append((m,rc,*st,revision,dig))
  return 'ok' if rc==0 else 'failed'
 except Exception as ex:
  (d/'failure').write_text(str(ex)+'\n'); return 'failed'
def worker():
 while True:
  with lock:
   todo=[m for m in order if m not in status]
   pick=None
   for m in todo:
    ds=[status.get(x) for x in deps[m]]
    if any(s in ('failed','blocked') for s in ds): status[m]='blocked'; continue
    if all(s=='ok' for s in ds): pick=m; status[m]='running'; break
   if pick is None:
    if any(s=='running' for s in status.values()): pass
    else: return
  if pick is None: time.sleep(2); continue
  r=run(pick)
  with lock: status[pick]=r
ts=[threading.Thread(target=worker) for _ in range(3)]
[t.start() for t in ts]; [t.join() for t in ts]
with (RC/'ledger.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(('module','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'))
 for r in sorted(rows,key=lambda r:order.index(r[0])): w.writerow(r)
with (RC/'status.tsv').open('w') as f:
 for m in order: f.write(f'{m}\t{status.get(m)}\n')
(RC/'DONE').touch()
