#!/usr/bin/env python3
"""Audit each available root once, keeping raw output in this host job."""
import csv,hashlib,os,pathlib,re,shutil,subprocess,sys
W=pathlib.Path.cwd();J=W/'phase2audit';T=J/'tree';E=T/'evidence/p4carry-20261126';H=pathlib.Path.home();revision=sys.argv[1];status_path=W/sys.argv[2]
status={r['module']:r['status'] for r in csv.DictReader(status_path.open(),delimiter='\t')}; roots=list(csv.DictReader((E/'ROOTS-2.tsv').open(),delimiter='\t')); R=H/'project-offloads/rootswitch';LIB=H/'project-offloads/future-version-20261111/x3/aeneas-src/backends/lean'
paths=[W/'objects',R/'objects-emission',R/'objects',H/'project-offloads/codex-pv-unify-20261125/objects',H/'project-offloads/codex-pv-unify-cert-20261125/objects']
paths += [q for p in ('Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib') if (q:=LIB/'.lake/packages'/p/'.lake/build/lib/lean').is_dir()];paths+=[H/'project-offloads/future-version-20261111/x20/aeneas-objs']
env=dict(os.environ,PATH=str(H/'.elan/bin')+':'+os.environ['PATH'],ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0-rc2',LEAN_PATH=os.pathsep.join(map(str,paths)),STREAMB_CAP_G='6')
receipts=J/'receipts';receipts.mkdir();objects=J/'objects';objects.mkdir();ledger=[];audit=[]
for i,r in enumerate(roots,1):
 n=r['module'];source=T/r['audit_source'];digest=hashlib.sha256(source.read_bytes()).hexdigest()
 if status.get(n)!='compiled': audit.append((n,r['declaration'],'unavailable','-','-'));continue
 if shutil.disk_usage(J).free<62*1024**3: audit.append((n,r['declaration'],'paused: disk guard','-','-'));continue
 subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,check=True,stdout=(receipts/(str(i)+'.admission')).open('w'),stderr=subprocess.STDOUT)
 if shutil.disk_usage(J).free<62*1024**3: audit.append((n,r['declaration'],'paused: disk guard','-','-'));continue
 timing=receipts/(str(i)+'.time');output=receipts/(str(i)+'.output')
 cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=5G','-p','MemoryMax=6G','-p','MemorySwapMax=0','/usr/bin/time','-f','%e\t%M\t%W','-o',str(timing),'timeout','-k','5s','600s','lake','env','env','LEAN_PATH='+env['LEAN_PATH'],'lean','--root='+str(source.parent),'-j1','-M5000','-DElab.async=false','-o',str(objects/(source.stem+'.olean')),str(source)]
 with output.open('w') as f:rc=subprocess.run(cmd,cwd=LIB,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 stats=timing.read_text().strip().splitlines()[-1].split('\t') if timing.exists() and timing.stat().st_size else ['unknown']*3
 if len(stats)!=3:stats=['unknown']*3
 text=output.read_text(errors='replace');text=re.sub(r'(?m)^Running as unit:.*\n','',text);text=re.sub(r'/(?:[^\s:]+/)+[^\s:]+','[path]',text)
 m=re.search(r'depends on axioms:\s*\[[^]]*\]|does not depend on any axioms',text,re.S);ax=' '.join(m.group(0).split()) if m else 'unavailable'
 audit.append((n,r['declaration'],'ok' if rc==0 else 'failed',' '.join(text.split()),ax));ledger.append((source.stem,rc,*stats,revision,digest))
for filename,header,rows in [('AUDIT-2-66.tsv',['module','declaration','status','check_output','axioms'],audit),('AUDIT-LEDGER-2.tsv',['target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'],ledger)]:
 with (J/filename).open('w',newline='') as f:
  writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(header);writer.writerows(rows)
print('audited',sum(r[2]=='ok' for r in audit),'of',len(audit))
