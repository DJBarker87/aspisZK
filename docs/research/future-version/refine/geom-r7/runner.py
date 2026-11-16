import pathlib,json,hashlib,subprocess,os,time,collections
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111'); D=W/'p0/geom'; R=D/'r7'
m=json.loads((R/'manifest.json').read_text());env=os.environ.copy();env['LEAN_PATH']=str(D/'objs')+':'+(W/'p0/lead/lean_path_verifier_bind.txt').read_text().strip();env['FV_CAP_G']='8'
def run(n,source,output):
 attempt='GEOM-r7-'+n.lower()+'-'+str(time.time_ns())
 while (W/'p0/HOLD').exists():
  print('HOLD '+n,flush=True);time.sleep(180)
 h=hashlib.sha256(source.read_bytes()).hexdigest()
 argv=['bash',str(W/'fv_slot.sh'),attempt,'180','/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false','-o',str(output)+'.new',str(source)]
 print('START '+n+' '+attempt,flush=True)
 rc=subprocess.call(argv,env=env)
 receipt=W/'receipts'/attempt
 for name,val in [('source-sha256',h+'\n'),('source-revision',m['source_revision']+'\n'),('lean-path',env['LEAN_PATH']+'\n')]:
  (receipt/name).write_text(val)
 with (R/'attempts.jsonl').open('a') as f:f.write(json.dumps({'module':n,'attempt':attempt,'source_sha256':h,'source_revision':m['source_revision'],'lean_path':env['LEAN_PATH'],'driver_exit':rc})+'\n')
 if rc==75:return run(n,source,output)
 if rc:raise SystemExit(rc)
 if output.exists() or output.is_symlink():output.rename(D/'quarantine'/(output.name+'-'+attempt))
 pathlib.Path(str(output)+'.new').rename(output)
run('importgraph',R/'R7ImportGraph.lean',R/'R7ImportGraph.olean')
(R/'import-graph.tsv.new').rename(R/'import-graph.tsv')
g=collections.defaultdict(list)
for l in (R/'import-graph.tsv').read_text().splitlines():
 a,b=l.split('\t');g[a].append(b)
def path(n,seen=None):
 if n=='R0P.Core':return [n]
 seen=set() if seen is None else seen
 if n in seen:return None
 seen.add(n)
 for b in g[n]:
  p=path(b,seen)
  if p:return [n]+p
 return None
checks=[]
for x in m['modules']:
 n=x['module'];p=path(n);checks.append({**x,'reaches_R0P_Core':bool(p),'witness_path':p})
(R/'reachability.json').write_text(json.dumps(checks,indent=2)+'\n')
for x in checks:
 if not x['reaches_R0P_Core']:continue
 n=x['module'];s=D/'src'/(n+'.lean')
 assert hashlib.sha256(s.read_bytes()).hexdigest()==x['sha256'],n
 run(n,s,D/'objs'/(n+'.olean'))
run('finalaxioms',D/'src/AspisGeomRound6Audit.lean',D/'objs/AspisGeomRound6Audit.olean')
(R/'DONE').write_text('success\n');print('DONE',flush=True)
