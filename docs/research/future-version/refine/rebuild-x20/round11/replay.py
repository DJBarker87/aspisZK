"""Host: three sequential committed-source compiles, exact retained unbound path."""
from pathlib import Path
import os,json,subprocess,time,datetime,hashlib,re
W=Path('/home/dombarker/project-offloads/future-version-20261111');L=W/'p0/rebuild-x20';D=L/'round11'
T=Path('/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean')
plan=json.loads((D/'plan.json').read_text());pre=json.loads((D/'preflight.json').read_text());rows=[]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save():
 p=D/'replay.json.new';p.write_text(json.dumps(dict(revision=plan['revision'],LEAN_PATH=pre['path_content'].strip(),results=rows),indent=2)+'\n');p.rename(D/'replay.json')
assert not (D/'replay.json').exists()
for m in plan['modules']:
 name=m['module'];src=D/'src'/(name+'.lean');out=D/'out'/(name+'.olean');assert sha(src)==m['source_sha256'];assert not out.exists()
 assert sha(L/'final/lean_path_unbound.txt')==pre['path_sha256']
 while (W/'p0/HOLD').exists():
  print('HOLD; waiting',flush=True);time.sleep(180)
 attempt='REBUILD-X20-R11-'+name+'-'+str(time.time_ns())
 cmd=[str(T),'-j1','-M7000','-DElab.async=false','-R',str(D/'src'),'-o',str(out),str(src)]
 checked=datetime.datetime.now(datetime.timezone.utc).isoformat()
 assert not (W/'p0/HOLD').exists()
 print('START',attempt,flush=True)
 rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':pre['path_content'].strip()})
 R=W/'receipts'/attempt;receipt={p.name:p.read_text() for p in R.iterdir() if p.is_file()}
 row=dict(module=name,source=m['path'],source_revision=plan['revision'],source_sha256=sha(src),attempt=attempt,command=cmd,hold_checked_absent_utc=checked,exit=rc,receipt=receipt,comparisons=[])
 rows.append(row);save();assert rc==0,(name,receipt)
 printed=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",receipt['stdout.log'],re.S)
 assert len(printed)==len(re.findall(r'^#print axioms ',src.read_text(),re.M)),name
 for n,display in printed:
  axioms=sorted(s.strip() for s in display.split(',') if s.strip());baselines=m['landing_axioms'].get(n,[])
  assert baselines,(name,n)
  assert all(axioms==sorted(b['axioms']) for b in baselines),(n,axioms,baselines)
  assert set(axioms)<=set(['propext','Classical.choice','Quot.sound'])
  row['comparisons'].append(dict(declaration=n,axioms=axioms,landing_records=baselines,equal=True))
 row['object_sha256']=sha(out);save();print('PASS',name,len(printed),flush=True)
# Neither Lean nor controller has written to the published hard-linked objects.
for r in pre['files']:
 for root in [Path(pre['original']),Path(pre['replacement'])]:
  p=root/r['relative'];s=p.stat();assert (s.st_dev,s.st_ino,s.st_size)==(r['device'],r['inode'],r['size']) and sha(p)==r['sha256']
 p=Path(pre['original'])/r['relative'];assert p.is_symlink()==r['symlink'] and (not r['symlink'] or os.readlink(p)==r['link_text'])
print('DONE; original and published objects unchanged',flush=True)
(D/'complete.json').write_text(json.dumps(dict(exit=0,compiles=len(rows),axiom_comparisons=sum(len(r['comparisons']) for r in rows),original_and_published_objects_unchanged=True))+'\n')
