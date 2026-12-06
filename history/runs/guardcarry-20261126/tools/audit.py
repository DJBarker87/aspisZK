#!/usr/bin/env python3
import csv, hashlib, os, pathlib, re, shutil, subprocess, sys
W=pathlib.Path.cwd(); J=W/'audit'; T=J/'tree'; E=T/'evidence/guardcarry-20261126'; H=pathlib.Path.home(); revision=sys.argv[1]
roots=list(csv.DictReader((E/'ROOTS.tsv').open(),delimiter='\t')); source=E/'GuardCarryAudit.lean'; receipts=J/'receipts';receipts.mkdir(); objects=J/'objects';objects.mkdir()
R=H/'project-offloads/rootswitch';LIB=H/'project-offloads/future-version-20261111/x3/aeneas-src/backends/lean'
paths=[W/'objects',R/'objects-emission',R/'objects',H/'project-offloads/codex-pv-unify-20261125/objects',H/'project-offloads/codex-pv-unify-cert-20261125/objects']
paths += [q for p in ('Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib') if (q:=LIB/'.lake/packages'/p/'.lake/build/lib/lean').is_dir()];paths += [H/'project-offloads/future-version-20261111/x20/aeneas-objs']
env=dict(os.environ,PATH=str(H/'.elan/bin')+':'+os.environ['PATH'],ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0-rc2',LEAN_PATH=os.pathsep.join(map(str,paths)),STREAMB_CAP_G='6')
if shutil.disk_usage(W).free<62*1024**3: raise RuntimeError('disk guard')
subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,check=True,stdout=(receipts/'admission').open('w'),stderr=subprocess.STDOUT)
if shutil.disk_usage(W).free<62*1024**3: raise RuntimeError('disk guard after admission')
timing=receipts/'time';output=receipts/'output'
cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=5G','-p','MemoryMax=6G','-p','MemorySwapMax=0','/usr/bin/time','-f','%e\t%M\t%W','-o',str(timing),'timeout','-k','5s','600s','lake','env','env','LEAN_PATH='+env['LEAN_PATH'],'lean','--root='+str(E),'-j1','-M5000','-DElab.async=false','-o',str(objects/'GuardCarryAudit.olean'),str(source)]
with output.open('w') as f:rc=subprocess.run(cmd,cwd=LIB,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
stats=timing.read_text().strip().splitlines()[-1].split('\t') if timing.exists() and timing.stat().st_size else ['unknown']*3
with (J/'LEDGER.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256']);w.writerow(['GuardCarryAudit',rc,*stats,revision,hashlib.sha256(source.read_bytes()).hexdigest()])
t=output.read_text(errors='replace'); rows=[]
for r in roots:
 n=r['declaration']; pattern=re.compile(r'(?ms)^'+re.escape(n)+r'\s*:(.*?)(?=^\''+re.escape(n)+r"' (?:depends on axioms:|does not depend on any axioms))")
 check=pattern.search(t);axiom=re.search(r"'"+re.escape(n)+r"' (depends on axioms:\s*\[[^]]*\]|does not depend on any axioms)",t,re.S)
 rows.append((r['module'],n,'ok' if rc==0 and check and axiom else 'unavailable',' '.join(check.group(0).split()) if check else '-', ' '.join(axiom.group(1).split()) if axiom else '-'))
with (J/'AUDIT-66.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','declaration','status','check_output','axioms']);w.writerows(rows)
print('exit',rc,'audited',sum(r[2]=='ok' for r in rows),'of',len(rows))
