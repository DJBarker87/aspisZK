from pathlib import Path
import os,subprocess,json,hashlib,time,re
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20';T=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
plan=json.loads((D/'source-plan.json').read_text()); rows={r['module']:r for r in plan['modules']};g=json.loads((D/'build-graph.json').read_text());aff=set(json.loads((D/'affected.json').read_text()));cls=json.loads((D/'import-classification.json').read_text()); blocked={r['module']:['source-provenance: no byte-identical committed same-named source at frozen origin'] for r in plan['missing']}
# New complete namespace overlays first. Never copy or change any old object.
outs=[D/'refine-objs',D/'bind-objs',D/'model-objs',D/'r33-objs']
for p in outs:p.mkdir(exist_ok=True)
oldroots=[Path(r['root']) for r in cls if '/p0/' in r['root']]+[W/'x6/objs']
# Old roots serve only the proven Aeneas-free subgraph; preflight below forbids any affected fallback.
pk=(W/'x20/packages-path.txt').read_text().strip();joint=(W/'x20/joint-lean-path.txt').read_text().strip()
lp=':'.join(map(str,outs+oldroots))+':'+joint
for name in ['verifier_bind','pool_bind','joint']:(D/f'lean_path_{name}.txt').write_text(lp+'\n')
(D/'input-environments.json').write_text(json.dumps({str(p):p.read_text() if p.exists() else None for p in [W/'p0/lead/lean_path_verifier_bind.txt',W/'p0/lead/lean_path_pool_bind.txt',W/'x20/lean_path_verifier_bind.txt',W/'x20/lean_path_pool_bind.txt',W/'x20/joint-lean-path.txt',W/'x20/packages-path.txt']},indent=2))
# Recursive source/header dependency graph; all dependencies must be known.
order=[];active=set();seen=set()
def visit(m):
 if m in seen:return
 if m in active:raise RuntimeError('cycle '+m)
 active.add(m)
 for d in g.get(m,[]):visit(d)
 active.remove(m);seen.add(m)
 if m in rows:order.append(m)
# Prerequisite objects before the landed refinement closure, then smallest independent sources first.
for m in sorted(rows,key=lambda m:(rows[m]['landed'],(D/'src'/(m.replace('.','/')+'.lean')).stat().st_size,m)):visit(m)
(D/'order.txt').write_text('\n'.join(order)+'\n');previous=json.loads((D/'results.json').read_text());results=previous['results'];done={r['module'] for r in results if r.get('status')=='pass'};blocked.update(previous['blocked']);finished={r['module'] for r in results}
def reasons(m,vis=None):
 if m in blocked:return [m]
 vis=set() if vis is None else vis
 if m in vis:return []
 vis.add(m);bad=[]
 for d in g.get(m,[]):
  if d in rows and d not in done:bad.append(d)
  elif d in aff and d not in rows and not d.startswith(('Aeneas','AspisX1.','AspisX2.')):bad.append(d)
  else:bad+=reasons(d,vis)
 return sorted(set(bad))
for m in order:
 if m in finished:continue
 r=rows[m].copy();bad=reasons(m)
 if bad:
  blocked[m]=bad;r.update(status='blocked',blocked_by=bad);results.append(r)
 else:
  p=D/'src'/(m.replace('.','/')+'.lean');assert hashlib.sha256(p.read_bytes()).hexdigest()==r['source_sha256']
  out=outs[0]  # One complete root for every new namespace.
  dest=out/(m.replace('.','/')+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
  attempt='REBUILD-X20-'+m.replace('.','_')+'-'+str(time.time_ns());cmd=[str(T),'-j1','-M7000','-DElab.async=false','-R',str(D/'src'),'-o',str(dest),str(p)]
  r.update(attempt=attempt,command=cmd,LEAN_PATH=lp,output=str(dest));print('START',m,attempt,flush=True)
  rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'LEAN_PATH':lp,'FV_CAP_G':'8'})
  receipt=W/'receipts'/attempt;r.update(exit=rc,status='pass' if rc==0 else 'failed',receipt={x.name:x.read_text() for x in receipt.iterdir() if x.is_file()})
  bases=json.loads((D/'axioms-baselines.json').read_text()); axtext=r['receipt'].get('stdout.log','')
  comparisons=[]
  for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",axtext):
   name=match[1]
   if name not in bases:continue
   actual=sorted(x.strip() for x in match[2].split(',') if x.strip());base=bases[name];same=actual==base['axioms']
   comparisons.append(dict(theorem=name,record=base['record'],expected=base['axioms'],actual=actual,match=same))
   if not same:r['status']='axioms-failed';blocked[m]=['axioms mismatch '+name];rc=1
  r['axioms_comparisons']=comparisons
  if rc:blocked[m]=['compile exit '+str(rc)];print('FAILURE',m,r['receipt'].get('stdout.log','')[-6000:],r['receipt'].get('stderr.log',''),flush=True)
  else:done.add(m)
  print('END',m,rc,flush=True)
 results.append(r) if not bad else None
 (D/'results.json.tmp').write_text(json.dumps(dict(revision=plan['revision'],results=results,missing_sources=plan['missing'],blocked=blocked),indent=2));(D/'results.json.tmp').replace(D/'results.json')
print('DONE',len(done),'passed',sum(r.get('status')=='failed' for r in results),'failed',len(blocked),'blocked',flush=True)
