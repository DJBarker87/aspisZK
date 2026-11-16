import pathlib,os,subprocess,json,hashlib,time,re,collections
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111'); L=W/'p0/wts'; D=L/'r7'; rows=json.loads((D/'manifest.json').read_text()); by={x['module']:x for x in rows}
LP=str(L/'objs')+':'+(W/'p0/lead/lean_path_verifier_bind.txt').read_text().strip(); lean='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'; receipts=[]
def put(p,d):
 q=pathlib.Path(str(p)+'.new'); q.write_text(json.dumps(d,indent=2)+'\n');q.replace(p)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(mod,src,kind,output=None):
 assert mod not in by or sha(src)==by[mod]['sha256']
 while True:
  while (W/'p0/HOLD').exists():print('HOLD waiting',flush=True);time.sleep(180)
  a='WTS-r7-'+kind+'-'+mod+'-'+str(time.time_ns())
  argv=['env','LEAN_PATH='+LP,lean,'-j1','-M7000','-DElab.async=false','-R',str(src.parent)]
  if output:argv+=['-o',str(output)+'.new']
  argv+=[str(src)]
  # Recheck HOLD after admission, immediately before Lean executes.
  guard=['bash','-c','test ! -e "$1" || exit 75; shift; exec "$@"','r7-hold',str(W/'p0/HOLD')]+argv
  print('START',a,flush=True); env=os.environ.copy();env['FV_CAP_G']='8'
  rc=subprocess.run(['bash',str(W/'fv_slot.sh'),a,'600']+guard,env=env).returncode
  rp=W/'receipts'/a
  raw={p.name:p.read_text() for p in rp.iterdir() if p.is_file()}
  e=int(raw.get('exit',str(rc)).strip()); t=raw.get('time.log','')
  def match(pattern):
   m=re.search(pattern,t);return m[1] if m else None
  entry=dict(attempt=a,module=mod,kind=kind,source=str(src),source_revision=rows[0]['source_revision'],sha256=sha(src),LEAN_PATH=LP,argv=argv,exit=e,wall=match(r'Elapsed .*?: (.*)'),peak_RSS_KiB=match(r'Maximum resident set size.*?: (\d+)'),swaps=match(r'Swaps: (\d+)'),receipt=raw)
  receipts.append(entry);put(L/'R7-COMPILES.json',receipts)
  if rc==75 or e==75:print('REFUSED/HOLD retry',a,flush=True);time.sleep(60);continue
  if e!=0:print('FAIL',mod,raw.get('stdout.log'),raw.get('stderr.log'),flush=True);return False
  assert mod not in by or sha(src)==by[mod]['sha256']
  if output:
   q=L/'quarantine'/a;q.mkdir(parents=True)
   if output.exists():output.rename(q/output.name)
   pathlib.Path(str(output)+'.new').rename(output)
  print('DONE',mod,entry['wall'],entry['peak_RSS_KiB'],flush=True);return True
assert subprocess.run(['bash',str(W/'p0/env/check_env.sh')]).returncode==0
for r in rows: assert sha(D/'src'/(r['module']+'.lean'))==r['sha256']
if not run('R7ImportGraph',D/'R7ImportGraph.lean','graph'):raise SystemExit(1)
(L/'R7-import-graph.tsv.new').replace(L/'R7-import-graph.tsv')
g={}
for line in (L/'R7-import-graph.tsv').read_text().splitlines():
 m,_,i=line.partition('\t');g.setdefault(m,set());g[m].update([i] if i else [])
def closure(m):
 seen=set();paths={m:[m]};todo=[m]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n)
  assert n in g, 'incomplete graph '+n
  for dep in sorted(g[n]):
   if dep not in paths:paths[dep]=paths[n]+[dep]
   todo.append(dep)
 return seen,paths
reused={'AspisWeightsContextReaders','AspisWeightsPreparedInputs','AspisWeightsContextNative','AspisWeightsEqualityTableInputs','AspisWeightsRound5Audit','AspisWeightsHweights'}
results=[]
for r in rows:
 m=r['module'];cl,paths=closure(m)
 results.append(dict(**r,remaining_67=m not in reused,reaches_R0P_Core='R0P.Core' in cl,direct_imports=sorted(g[m]),closure_count=len(cl),tool_output={'tool':'R7ImportGraph.lean (Lean environment moduleData.imports) + run.py closure','graph_sha256':sha(L/'R7-import-graph.tsv'),'path_to_R0P_Core':paths.get('R0P.Core'),'closure_modules':sorted(cl)},action='reuse_clean_compile' if m in reused else 'recompile' if 'R0P.Core' in cl else 'no_recompile_needed'))
put(L/'R7-DEPENDENCIES.json',results)
ordered=[];seen=set()
def visit(m):
 if m in seen:return
 seen.add(m)
 for n in sorted(g[m]):
  if n in by:visit(n)
 ordered.append(m)
for m in sorted(by):visit(m)
todo=[m for m in ordered if m not in reused and next(r for r in results if r['module']==m)['reaches_R0P_Core']]
put(L/'R7-ORDER.json',todo);print('PLAN',len(todo),'recompiles;',67-len(todo),'unaffected',flush=True)
failed=[]
for m in todo:
 if not run(m,D/'src'/(m+'.lean'),'compile',L/'objs'/(m+'.olean')):failed.append(m);break
if not failed:
 for m in ['AspisWeightsRound5Audit','AspisWeightsHweights']:
  if not run(m,D/'src'/(m+'.lean'),'final-audit'):failed.append(m);break
put(L/'R7-RESULT.json',dict(failed=failed,complete=not failed,planned=todo,LEAN_PATH=LP,source_revision=rows[0]['source_revision']))
print('FINAL',failed,flush=True)
