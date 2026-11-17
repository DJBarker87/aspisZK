from pathlib import Path
import json,hashlib,os,subprocess,time,re
W=Path('/home/dombarker/project-offloads/future-version-20261111');L=W/'p0/rebuild-x20';D=L/'final';D.mkdir(exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,b):
 q=p.with_name(p.name+'.new');q.write_text(b);q.replace(p)
plan=json.loads((L/'landed-sources.json').read_text());base=json.loads((L/'oca-baseline.json').read_text());approved=(L/'lean_path_joint.txt').read_text();assert hashlib.sha256(approved.encode()).hexdigest()=='0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298'
assert all((L/f'lean_path_{k}.txt').read_text()==approved for k in ['verifier_bind','pool_bind','joint'])
lp=str(L/'round8/out')+':'+approved.strip();roots=list(map(Path,lp.split(':')))
symlinks=[]
for root in roots:
 assert root.is_dir(),root
 for p in [root,*root.parents]:
  if p.is_symlink():symlinks.append(str(p))
 symlinks+=subprocess.check_output(['find',str(root),'-type','l'],text=True).splitlines()
assert not symlinks,symlinks
files=[]
for k in ['verifier_bind','pool_bind','joint']:
 p=D/f'lean_path_{k}.txt';assert not p.exists() or p.read_text()==lp+'\n';put(p,lp+'\n');files.append(dict(path=str(p),content=p.read_text(),sha256=sha(p)))
evidence=[]
for n in [6,7,8]:
 for r in json.loads((L/f'round{n}/results.json').read_text())['results']:
  if r.get('object_sha256'):evidence.append(r)
coverage=[]
for r in plan['modules']:
 rel=r['module'].replace('.','/')+'.olean';obj=next((root/rel for root in roots if (root/rel).is_file()),None)
 x=dict(r,object=str(obj) if obj else None)
 if obj:
  h=sha(obj);matches=[e for e in evidence if e['module']==r['module'] and e['object_sha256']==h and e['source_sha256']==r['source_sha256']]
  x.update(object_sha256=h,status='MATCH' if matches else 'SOURCE_HASH_MISMATCH',provenance=[dict(output=e['output'],source_sha256=e['source_sha256'],source_revision=e.get('source_revision'),universe=e.get('universe')) for e in matches[-1:]])
 else:x['status']='NO_OBJECT'
 coverage.append(x)
report=dict(**{k:v for k,v in plan.items() if k!='modules'},environment_files=files,symlinks=symlinks,roots=list(map(str,roots)),modules=coverage,exceptions=[r for r in coverage if r['status']!='MATCH'],hold=dict(path=str(W/'p0/HOLD'),sha256=sha(W/'p0/HOLD')))
put(D/'coverage.json',json.dumps(report,indent=2)+'\n');print('COVERAGE',len(coverage),json.dumps(report['exceptions']),flush=True)
# Import-only smoke followed by the requested axiom inspection, once per file.
src=D/'Smoke.lean';put(src,'\n'.join('import '+m for m in ['AspisRR28ResidualJoin','AspisStage2TransportOCALib','AspisHonestAcceptedRun','AspisSemBEvaluate','AspisPoolWholeProcessStep','AspisRRObligationS3Fixed'])+'\nset_option pp.universes true\n#print axioms AspisRefine.Stage2.rust_failure_bound_oca_lib\n')
def axioms(s):
 return {n:sorted(x.strip() for x in v.split(',') if x.strip()) for n,v in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",s,re.S)}
name='AspisRefine.Stage2.rust_failure_bound_oca_lib';expected=axioms(base['stdout'])[name];results=json.loads((D/'smoke-receipts.json').read_text()) if (D/'smoke-receipts.json').exists() else []
for f in files:
 assert sha(W/'p0/HOLD')==report['hold']['sha256']
 attempt='REBUILD-X20-R9-'+Path(f['path']).stem+'-'+str(time.time_ns());cmd=['/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false',str(src)]
 rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'180',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':Path(f['path']).read_text().strip()})
 receipt={p.name:p.read_text() for p in (W/'receipts'/attempt).iterdir() if p.is_file()};actual=axioms(receipt.get('stdout.log','')).get(name)
 r=dict(attempt=attempt,command=cmd,target=str(src),source_sha256=sha(src),source_revision=plan['source_revision'],upstream=plan['upstream'],environment_file=f['path'],LEAN_PATH=lp,exit=rc,receipt=receipt,axioms=actual,baseline=base,axiom_comparison='EXACT_MATCH' if actual==expected else 'FAIL',hold_sha256=sha(W/'p0/HOLD'));results.append(r);put(D/'smoke-receipts.json',json.dumps(results,indent=2)+'\n');print('SMOKE',f['path'],rc,r['axiom_comparison'],flush=True)
 assert rc==0 and actual==expected
assert sha(W/'p0/HOLD')==report['hold']['sha256']
print('DONE; HOLD retained',flush=True)
