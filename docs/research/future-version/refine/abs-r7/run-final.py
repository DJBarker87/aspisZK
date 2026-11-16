import pathlib,os,subprocess,json,hashlib,time,re
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111'); L=W/'p0/abs'; D=L/'r7-final'; rows=json.loads((D/'manifest.json').read_text()); by={x['module']:x for x in rows}
LP=str(L/'objs')+':'+(W/'p0/lead/lean_path_verifier_bind.txt').read_text().strip(); lean='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'; receipts=[]
def put(p,d):
 q=pathlib.Path(str(p)+'.new');q.write_text(json.dumps(d,indent=2)+'\n');q.replace(p)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(mod,src,kind,output=None):
 h=sha(src)
 assert mod not in by or h==by[mod]['source_sha256']
 while True:
  while (W/'p0/HOLD').exists(): print('HOLD waiting',flush=True);time.sleep(180)
  a='ABS-r7-final-'+kind+'-'+mod.replace('.','-')+'-'+str(time.time_ns())
  argv=['env','LEAN_PATH='+LP,lean,'-j1','-M7000','-DElab.async=false','-R',str(D/'src')]
  if output:
   output.parent.mkdir(parents=True,exist_ok=True);argv+=['-o',str(output)+'.new']
  argv+=[str(src)]
  guard=['bash','-c','test ! -e "$1" || exit 76; shift; exec "$@"','abs-r7-hold',str(W/'p0/HOLD')]+argv
  print('START',mod,a,flush=True);env=os.environ.copy();env['FV_CAP_G']='8'
  rc=subprocess.run(['bash',str(W/'fv_slot.sh'),a,'600']+guard,env=env).returncode
  rp=W/'receipts'/a;raw={p.name:p.read_text() for p in rp.iterdir() if p.is_file()};e=int(raw.get('exit',str(rc)).strip());t=raw.get('time.log','')
  def match(pattern):
   m=re.search(pattern,t);return m[1] if m else None
  entry=dict(attempt=a,module=mod,kind=kind,source=str(src),source_revision=rows[0]['source_revision'],source_sha256=h,LEAN_PATH=LP,command=guard,exit=e,wall=match(r'Elapsed .*?: (.*)'),peak_RSS_KiB=match(r'Maximum resident set size.*?: (\d+)'),swap=match(r'Swaps: (\d+)'),axioms_output=raw.get('stdout.log',''),receipt=raw)
  receipts.append(entry);put(D/'COMPILES.json',receipts)
  if e in (75,76):print('REFUSED/HOLD',flush=True);time.sleep(60);continue
  if e!=0:print('FAIL',mod,raw.get('stdout.log'),raw.get('stderr.log'),flush=True);return False
  assert sha(src)==h
  if output:
   q=L/'quarantine'/a;q.mkdir(parents=True)
   if output.exists() or output.is_symlink():output.rename(q/output.name)
   pathlib.Path(str(output)+'.new').rename(output)
  print('DONE',mod,entry['wall'],entry['peak_RSS_KiB'],flush=True);return True
if not run('R7ImportGraph',D/'R7ImportGraph.lean','graph'):raise SystemExit(1)
(D/'import-graph.tsv.new').replace(D/'import-graph.tsv')
g={}
for line in (D/'import-graph.tsv').read_text().splitlines():
 m,_,i=line.partition('\t');g.setdefault(m,set()).update([i] if i else [])
def closure(m):
 seen=set();paths={m:[m]};todo=[m]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);assert n in g,'incomplete graph '+n
  for dep in sorted(g[n]):
   if dep not in paths:paths[dep]=paths[n]+[dep]
   todo.append(dep)
 return seen,paths
results=[]
for r in rows:
 m=r['module'];cl,paths=closure(m)
 results.append(dict(**r,reaches_R0P_Core='R0P.Core' in cl,direct_imports=sorted(g[m]),closure_count=len(cl),tool_output={'tool':'R7ImportGraph.lean environment.header.moduleData.imports + run.py transitive closure','graph_sha256':sha(D/'import-graph.tsv'),'path_to_R0P_Core':paths.get('R0P.Core'),'closure_modules_sha256':hashlib.sha256(('\n'.join(sorted(cl))+'\n').encode()).hexdigest(),'graph_artifact':'abs-r7/import-graph-final.tsv'}))
put(D/'DEPENDENCIES.json',results)
ordered=[];seen=set()
def visit(m):
 if m in seen:return
 seen.add(m)
 for n in sorted(g[m]):
  if n in by:visit(n)
 ordered.append(m)
for m in sorted(by):visit(m)
put(D/'ORDER.json',ordered);print('PLAN',len(ordered),flush=True)
for m in ordered:
 if m not in ['AspisFirstFixedCells', 'AspisFirstByteCells', 'AspisFirstOpeningCells', 'AspisFirstContextScans', 'AspisFirstContextWord', 'AspisFirstMixedDecode', 'AspisFirstSelectedContext', 'AspisFirstGammaContext', 'AspisFirstInitialContext', 'AspisFirstFoldEndpointOCA']:continue
 if not run(m,D/'src'/(m.replace('.','/')+'.lean'),'compile',L/'objs'/(m.replace('.','/')+'.olean')):raise SystemExit(1)
put(D/'RESULT.json',dict(complete=True,modules=ordered,LEAN_PATH=LP));print('FINAL COMPLETE',flush=True)
