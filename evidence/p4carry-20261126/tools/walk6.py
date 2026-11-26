#!/usr/bin/env python3
"""First carry walk. Run inside a new lane directory with a committed source tree."""
import csv, hashlib, os, pathlib, shutil, subprocess, sys, re
W=pathlib.Path.cwd(); J=W/'fixes/walk6'; T=J/'tree'; E=T/'evidence/p4carry-20261126'; H=pathlib.Path.home()
rows=list(csv.DictReader((E/'CARRY.tsv').open(),delimiter='\t')); by={r['module']:r for r in rows}
revision=sys.argv[1]; src=J/'src'; objects=W/'objects'; receipts=J/'receipts'
for p in (src,receipts): p.mkdir()
for r in rows:
 data=(T/r['source_path']).read_bytes()
 if r['module'] not in ('AspisPrivacyCertificate62e','AspisPrivacyCertificate63_65d','AspisPrivacyCertificate57gP','AspisPrivacyCertificate63_65y1','AspisPrivacyCertificate63_65ah','AspisPrivacyCertificate63_65z1','AspisPrivacyCertificate63_64z2','AspisPrivacyCertificate63_65ai','AspisPrivacyCertificate63_68a','AspisPrivacyCertificate63_69aa','R9PoolConcreteExperiment') and hashlib.sha256(data).hexdigest()!=r['sha256']: raise ValueError('source hash mismatch: '+r['module'])
 r['sha256']=hashlib.sha256(data).hexdigest()
 r['imports']=','.join(x for line in re.findall(r'^import[ \t]+([^\n]+)',data.decode(),re.M) for x in line.split())
 p=src.joinpath(*r['module'].split('.')).with_suffix('.lean'); p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(data)
R=H/'project-offloads/rootswitch'; LIB=H/'project-offloads/future-version-20261111/x3/aeneas-src/backends/lean'
paths=[objects,R/'objects-emission',R/'objects',H/'project-offloads/codex-pv-unify-20261125/objects',H/'project-offloads/codex-pv-unify-cert-20261125/objects']
paths += [q for p in ('Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib') if (q := LIB/'.lake/packages'/p/'.lake/build/lib/lean').is_dir()]
paths += [H/'project-offloads/future-version-20261111/x20/aeneas-objs']
if any(not p.is_dir() for p in paths): raise RuntimeError('required object directory missing')
env=dict(os.environ,PATH=str(H/'.elan/bin')+':'+os.environ['PATH'],ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0-rc2',LEAN_PATH=os.pathsep.join(map(str,paths)),STREAMB_CAP_G='6')
ledger=J/'LEDGER.tsv'; prior={r['module']:r['status'] for r in csv.DictReader((W/'fixes/walk5/STATUS.tsv').open(),delimiter='\t')}
fixed={'AspisPrivacyCertificate63_69aa'}
retry=set()
state={n:('compiled' if n in fixed else st) for n,st in prior.items() if st in ('compiled','failed') and n not in retry}
with ledger.open('w',newline='') as f: csv.writer(f,delimiter='\t',lineterminator='\n').writerow(('target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'))
for r in rows:
 n=r['module']
 if n in state: continue
 deps=set(r['imports'].split(',')) & set(by)
 if any(state.get(d)!='compiled' for d in deps): state[n]='blocked'; continue
 if shutil.disk_usage(W).free < 62*1024**3: print('STOP: free disk below 62 GiB',flush=True); break
 subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,check=True,stdout=(receipts/(n+'.admission')).open('w'),stderr=subprocess.STDOUT)
 if shutil.disk_usage(W).free < 62*1024**3: print('STOP: free disk below 62 GiB after admission',flush=True); break
 rel=pathlib.Path(*n.split('.')); obj=(objects/rel).with_suffix('.olean'); obj.parent.mkdir(parents=True,exist_ok=True)
 timing=receipts/(n+'.time'); output=receipts/(n+'.output')
 cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=5G','-p','MemoryMax=6G','-p','MemorySwapMax=0','/usr/bin/time','-f','%e\t%M\t%W','-o',str(timing),'timeout','-k','5s','600s','lake','env','env','LEAN_PATH='+env['LEAN_PATH'],'lean','--root='+str(src),'-j1','-M5000','-DElab.async=false','-o',str(obj),str((src/rel).with_suffix('.lean'))]
 with output.open('w') as f: rc=subprocess.run(cmd,cwd=LIB,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 stats=timing.read_text().strip().splitlines()[-1].split('\t') if timing.exists() and timing.stat().st_size else ['unknown']*3
 if len(stats)!=3: stats=['unknown']*3
 with ledger.open('a',newline='') as f: csv.writer(f,delimiter='\t',lineterminator='\n').writerow((n,rc,*stats,revision,r['sha256']))
 state[n]='compiled' if rc==0 else 'failed'; print(n,state[n],flush=True)
with (J/'STATUS.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(('module','status')); w.writerows((r['module'],state.get(r['module'],'not attempted')) for r in rows)
print('WALK6 FINISHED', {s:list(state.values()).count(s) for s in ('compiled','failed','blocked')},flush=True)
