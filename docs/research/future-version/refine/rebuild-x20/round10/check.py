"""Read-only host check; writes evidence only beside this local script. No Lean invocation."""
from pathlib import Path
import collections, datetime, difflib, hashlib, json, subprocess, time
D=Path(__file__).resolve().parent
BASE=D.parent

def git(*args):
    return subprocess.check_output(['git',*args])
def sha(b):
    return hashlib.sha256(b).hexdigest()
start=time.monotonic()
revision=git('rev-parse','origin/future-version').decode().strip()
assert subprocess.call(['git','merge-base','--is-ancestor','d2764e26541',revision])==0
prefix='docs/research/future-version/lean/refine/'
paths=git('ls-tree','-r','--name-only',revision,'--',prefix).decode().splitlines()
modules=[]
for p in paths:
    if not p.endswith('.lean'): continue
    rel=p[len(prefix):-5]
    if rel.startswith('bind/'): rel=rel[5:]
    if rel=='r33-436/AspisR33ConstantWalk': rel='AspisR33ConstantWalk'
    modules.append(dict(module=rel.replace('/','.'),path=p,source_sha256=sha(git('show',revision+':'+p))))
assert len({m['module'] for m in modules})==len(modules)
rename=sha(git('show','HEAD:'+prefix+'contracts/CoreArraySliceOps_sliceArrayEq.lean'))
assert rename=='1da5767df3dbff344d39c6dd181dbe22a24192ee08e1b5c1e58a1c0482972b56'
for m in modules:
    m['expected_source_sha256']=rename if m['module']=='contracts.CoreArraySliceOps_sliceArrayEq' else m['source_sha256']
plan=dict(upstream=revision,local_revision=git('rev-parse','HEAD').decode().strip(),modules=modules)
remote=r'''
from pathlib import Path
import collections,datetime,difflib,hashlib,json,time
W=Path('/home/dombarker/project-offloads/future-version-20261111');L=W/'p0/rebuild-x20'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
t0=time.monotonic();hold_before=sha(W/'p0/HOLD')
files=[]
for name in ['verifier_bind','pool_bind','joint']:
 gate=L/f'lean_path_{name}.txt';final=L/f'final/lean_path_{name}.txt'
 gb=gate.read_bytes();fb=final.read_bytes()
 assert hashlib.sha256(gb).hexdigest()=='0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298'
 assert hashlib.sha256(fb).hexdigest()=='f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2'
 gr=gb.decode().strip().split(':');fr=fb.decode().strip().split(':')
 additions=[r for r in fr if r not in gr]
 diff=''.join(difflib.unified_diff(gb.decode().splitlines(True),fb.decode().splitlines(True),fromfile=str(gate),tofile=str(final)))
 # Exact bytes must be the sole authorized output-root prepend.
 assert fb==(str(L/'round8/out')+':').encode()+gb, diff
 files.append(dict(gate=str(gate),final=str(final),gate_sha256=sha(gate),final_sha256=sha(final),gate_content=gb.decode(),final_content=fb.decode(),diff=diff,added_roots=additions))
assert len({f['final_content'] for f in files})==1
roots=[Path(r) for r in files[0]['final_content'].strip().split(':')]
evidence=collections.defaultdict(list)
for rel in ['round5/results.json','round5/delta/results.json','round5/flat-types/results.json','round6/results.json','round7/results.json','round8/results.json']:
 p=L/rel
 data=json.loads(p.read_text())
 for r in (data['results'] if isinstance(data,dict) else data):
  if not r.get('object_sha256') or (r.get('exit') not in [None,0]) or r.get('status')=='failed': continue
  receipt=r.get('receipt',{})
  compile_receipt=None
  if r.get('attempt') and r.get('exit')==0 and receipt.get('exit','').strip()=='0':
   compile_receipt=dict(attempt=r['attempt'],exit=0,command=r.get('command'),source=r.get('source'),source_sha256=r['source_sha256'],receipt_sha256=hashlib.sha256(json.dumps(receipt,sort_keys=True).encode()).hexdigest())
   assert sha(Path(r['source']))==r['source_sha256'], r['source']
  evidence[(r['module'],r['object_sha256'])].append(dict(compile_receipt=compile_receipt,record=str(p),output=r.get('output'),source_sha256=r['source_sha256'],source_revision=r.get('source_revision'),attempt=r.get('attempt'),status=r.get('status'),reuse_kind=r.get('reuse_kind'),universe=r.get('universe')))
tooling={'AspisR33ConstantWalk','AspisRefineEnv','BindImpactAudit','P0EnvAudit'}
unbound={'AspisDigGuard','AspisSemanticPublicEquation','AspisSemanticPublicFinding'}
rows=[]
for m in plan['modules']:
 copies=[]
 for i,root in enumerate(roots):
  p=root/(m['module'].replace('.','/')+'.olean')
  if not p.is_file():continue
  h=sha(p);ev=evidence[(m['module'],h)];sources=sorted({r['source_sha256'] for r in ev})
  copies.append(dict(root_index=i,root=str(root),object=str(p),object_sha256=h,recorded_source_sha256=sources,provenance=ev,has_compile_receipt=any(e['compile_receipt'] for e in ev),source_match=sources==[m['expected_source_sha256']]))
 exception='EXCLUDED_TOOLING' if m['module'] in tooling else 'UNBOUND_CONTEXT' if m['module'] in unbound else None
 status='NO_OBJECT' if not copies else 'MATCH' if copies[0]['source_match'] else 'SOURCE_HASH_MISMATCH'
 rows.append(dict(**m,exception=exception,status=status,copies=copies,shadowed_stale=[c for c in copies[1:] if c['recorded_source_sha256'] and c['recorded_source_sha256']!=[m['expected_source_sha256']]],unknown_provenance=[c for c in copies if not c['recorded_source_sha256']]))
hold_after=sha(W/'p0/HOLD');assert hold_before==hold_after
print(json.dumps(dict(upstream=plan['upstream'],local_revision=plan['local_revision'],checked_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),environment_files=files,roots=list(map(str,roots)),modules=rows,hold_before=hold_before,hold_after=hold_after,host_wall_seconds=time.monotonic()-t0),indent=2))
'''
proc=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input='plan='+repr(plan)+'\n'+remote,text=True,capture_output=True)
if proc.returncode:
    raise SystemExit(proc.stderr)
report=json.loads(proc.stdout)
rows=report['modules']
report['counts']=dict(modules=len(rows),non_exception_modules=sum(not r['exception'] for r in rows),non_exception_first_match=sum(not r['exception'] and r['status']=='MATCH' for r in rows),exceptions=dict(collections.Counter(r['exception'] for r in rows if r['exception'])),first_status=dict(collections.Counter(r['status'] for r in rows)),shadowed_stale_modules=sum(bool(r['shadowed_stale']) for r in rows),shadowed_stale_objects=sum(len(r['shadowed_stale']) for r in rows),unknown_provenance_objects=sum(len(r['unknown_provenance']) for r in rows),objects=sum(len(r['copies']) for r in rows),objects_with_compile_receipts=sum(c['has_compile_receipt'] for r in rows for c in r['copies']))
report['failures']=[r['module'] for r in rows if not r['exception'] and r['status']!='MATCH']
report['check_exit']=0 if not report['failures'] and not report['counts']['unknown_provenance_objects'] and report['counts']['objects_with_compile_receipts']==report['counts']['objects'] else 1
report['local_wall_seconds']=time.monotonic()-start
(D/'coverage.json').write_text(json.dumps(report,indent=2)+'\n')
(D/'paths.diff').write_text(''.join(f['diff'] for f in report['environment_files']))
print(json.dumps({k:report[k] for k in ['upstream','counts','failures','check_exit','host_wall_seconds','local_wall_seconds']},indent=2))
print('MISSING_COMPILE_RECEIPTS',[r['module'] for r in rows if any(not c['has_compile_receipt'] for c in r['copies'])])
print('SHADOWS',[(r['module'],[(c['root_index'],c['recorded_source_sha256']) for c in r['shadowed_stale']]) for r in rows if r['shadowed_stale']])

raise SystemExit(report['check_exit'])
