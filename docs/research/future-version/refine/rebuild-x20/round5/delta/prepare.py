import importlib.util,json,hashlib,gzip,tarfile,subprocess
from pathlib import Path
spec=importlib.util.spec_from_file_location('audit','docs/research/future-version/refine/rebuild-x20/tools/check_import_resolution.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
t=a.Tree('76a8dc55cac1cf2ff32f9ce2b85995c0428d4ed7');revision=t.revision
D=Path('/tmp/rebuild-x20-round5-delta-final');D.mkdir(exist_ok=True)
R=Path('docs/research/future-version/refine/rebuild-x20/round5/delta')
base={};land={};xr=a.EVIDENCE+'x6-ported-src/'
for row in json.loads(t.read(xr+'provenance/module-manifest.json')):
 p=xr+row['path'];assert a.sha(t.read(p))==row['sha256'];base[row['module']]=p
for p in sorted(t.paths):
 if p.startswith('docs/research/future-version/lean/') and not p.startswith(a.REFINE) and p.endswith('.lean'):base.setdefault(a.module(p,'docs/research/future-version/lean/'),p)
for row in json.loads(t.read(a.RECORD+'rebuild-x20/source-plan.json'))['modules']:
 if row['committed_path'] in t.paths:base.setdefault(row['module'],row['committed_path'])
for p in sorted(t.paths):
 if p.startswith(a.REFINE) and p.endswith('.lean'):
  root=next((r for r in [a.REFINE+'bind/',a.REFINE+'r33-436/'] if p.startswith(r)),a.REFINE);m=a.module(p,root);assert m not in land;land[m]=p
unbound={m:p for m,p in land.items() if '/bind/' not in p}
unbound['BindImpactAudit']=land['BindImpactAudit']
maps={'bound':dict(base,**land),'unbound':dict(base,**unbound)}
prebound=['AspisDigGuard','AspisSemanticPublicFinding','AspisSemanticPublicEquation','BindImpactAudit']
# No source changes: the two historical findings and baseline-only inspector are separate targets.
old=json.loads(gzip.decompress(Path('docs/research/future-version/refine/rebuild-x20/round4/import-resolution.json.gz').read_bytes()))
five=old['modules_without_recorded_lean_path_receipt'];nineteen=old['range_shim_affected_landed_modules']
priority=['TrustedStd_rangeClone','R0P.PositivityChain','R0P.Zerocheck','R0P.CopyRegistry','R0P.LogUpCompress']+five+nineteen
nodes={};orders={};missing=[]
for universe,mp in maps.items():
 seen=set();active=set();order=[]
 def visit(m):
  if m in seen:return
  if m=='Aeneas' or m.startswith(('Aeneas.','AeneasMeta.','AspisX1.','AspisX2.','AspisShared.','Mathlib.','Lean.','Std.','Init.')) or m in ['Std','Lean','Init','Aesop','Batteries','Qq']:return
  if m not in mp:missing.append([universe,m]);return
  assert m not in active,(universe,m)
  active.add(m);p=mp[m];b=t.read(p);deps=a.imports(b)
  for dep in deps:visit(dep)
  active.remove(m);seen.add(m);order.append(m)
  depskeys=[nodes[universe+':'+dep]['key'] if universe+':'+dep in nodes else 'accepted-x20-or-upstream:'+dep for dep in deps]
  key=a.sha((a.sha(b)+'\n'+'\n'.join(depskeys)).encode())
  r=dict(module=m,path=p,source_sha256=a.sha(b),git_blob=t.paths[p],imports=deps,key=key,landed=m in land,universe=universe)
  nodes[universe+':'+m]=r
  out=D/universe/'src'/(m.replace('.','/')+'.lean');out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(b)
 targets=([m for m in priority if m in mp and m not in prebound]+[m for m in land if m not in prebound]) if universe=='bound' else prebound
 for m in targets:visit(m)
 orders[universe]=order
# Classes follow transitive program imports, not filename spelling.
def programs(uid,seen=None):
 seen=set() if seen is None else seen
 if uid in seen:return set()
 seen.add(uid);r=nodes[uid];out=set()
 for dep in r['imports']:
  if dep.startswith('AspisX1.'):out.add('verifier')
  if dep.startswith('AspisX2.'):out.add('pool')
  k=r['universe']+':'+dep
  if k in nodes:out|=programs(k,seen)
 return out
for uid,r in nodes.items():
 ps=programs(uid);r['class']='joint' if len(ps)==2 else next(iter(ps)) if ps else 'model'
# Reuse only x6 objects whose complete source closure is unchanged and Aeneas-free.
reuse_memo={}
def reuse(uid):
 if uid in reuse_memo:return reuse_memo[uid]
 r=nodes[uid];ok=r['path'].startswith(xr)
 for dep in r['imports']:
  k=r['universe']+':'+dep
  if k in nodes:ok=ok and reuse(k)
  elif dep=='Aeneas' or dep.startswith(('Aeneas.','AeneasMeta.','AspisX1.','AspisX2.','AspisShared.')):ok=False
 reuse_memo[uid]=ok;return ok
for uid,r in nodes.items():r['reuse_x6_aeneas_free']=reuse(uid)
plan=dict(revision=revision,upstream=subprocess.check_output(['git','rev-parse','origin/future-version']).decode().strip(),previous_frozen='3b29d43dbc4f9ad740c2c9969735258caa3cc6bf',nodes=nodes,orders=orders,prebinding_targets=prebound,unknown_receipt_modules=five,shim_importers=nineteen,missing=missing)
assert not missing,missing
(R/'source-plan.json').write_text(json.dumps(plan,indent=2)+'\n');(D/'plan.json').write_text(json.dumps(plan))
with tarfile.open(D/'sources.tar.gz','w:gz') as tar:
 for u in maps:tar.add(D/u,arcname=u)
 tar.add(D/'plan.json',arcname='plan.json')
print('revision',revision,'landed',len(land),'orders',{u:len(o) for u,o in orders.items()},'reuse',sum(r['reuse_x6_aeneas_free'] for r in nodes.values()),'new compile keys',len(set(r['key'] for r in nodes.values() if not r['reuse_x6_aeneas_free'])),'unique recursive keys',len(set(r['key'] for r in nodes.values())))
t.close()
