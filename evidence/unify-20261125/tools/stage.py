#!/usr/bin/env python3
"""Stage one selected source per module from a self-contained git snapshot."""
import argparse,csv,hashlib,io,pathlib,subprocess,sys,re,graphlib,collections
P=argparse.ArgumentParser();P.add_argument('--revision',default='HEAD');P.add_argument('--materialise',action='store_true');P.add_argument('--stage');P.add_argument('--initial-origin-fallback',action='store_true');a=P.parse_args()
sys.path.insert(0,str(pathlib.Path(__file__).parent));sys.argv=['prepare.py','library']
from prepare import E,show,git,table,write,sha,clean,CODE,COMPOSE,SPEC
revision=git('rev-parse',a.revision).decode().strip()
roots=table(show(revision,str(E/'ROOTS.tsv')))
selection=collections.defaultdict(list)
for r in table(show(revision,'artefact/selection/SELECTION.tsv')):selection[r['module']].append(r)
# Accepted repair rows refer to the commit containing their source change.
repair_path=str(E/'UNIFY-REPAIRS.tsv')
repair_rows=table(show(revision,repair_path)) if git('ls-tree','--name-only',revision,repair_path).strip() else []
repairs={r['module']:r for r in repair_rows}
fallback=None
def privacy_fallback(m):
 global fallback
 if fallback is None:
  fallback={}
  for env,c in [('code',CODE),('compose',COMPOSE)]:
   for r in table(show(c,f'evidence/repro-20261124/{env}/MANIFEST.tsv')):
    fallback.setdefault(r['module'],dict(module=r['module'],rule='LEAD TO CONFIRM',source_path=r.get('candidate_source',r.get('selected_source')),commit=c,sha256=r['sha256']))
  for p in git('ls-tree','-r','--name-only',SPEC,'lean/').decode().splitlines():
   if p.endswith('.lean'):fallback.setdefault(p[5:-5].replace('/','.'),dict(module=p[5:-5].replace('/','.'),rule='LEAD TO CONFIRM',source_path=p,commit=SPEC,sha256=sha(show(SPEC,p))))
 return fallback[m].copy()
lib={'Aeneas','AeneasMeta','Lake','Mathlib','Batteries','Aesop','Qq','Lean','Std','Init','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Cli'}
def imports(s):
 return [m for line in clean(s).splitlines() if re.match(r'^\s*(public\s+)?import\s',line) for m in re.sub(r'^\s*(public\s+)?import\s+(?:all\s+)?','',line).split()]
rows={};texts={};findings=[]
def visit(m):
 if m in rows or m.split('.')[0] in lib:return
 candidates=selection.get(m,[])
 if m.startswith('ProverAspis.'):
  candidates=[r for r in candidates if r['from']=='code']
 if len(candidates)==1 and candidates[0]['source_path']:q=candidates[0].copy()
 else:
  q=privacy_fallback(m);findings.append(dict(module=m,finding='missing or multiple selection sources; privacy fallback',status='LEAD TO CONFIRM'))
 if m in repairs:q.update(commit=repairs[m]['commit'],sha256=repairs[m].get('new_sha256',repairs[m].get('new sha256')))
 try:s=show(revision,q['source_path'])
 except subprocess.CalledProcessError:
  if not a.initial_origin_fallback:raise
  s=show(q['commit'],q['source_path'])
 assert sha(s)==q['sha256'],m
 deps=imports(s);rows[m]={k:q[k] for k in ['module','rule','source_path','commit','sha256']};rows[m]['imports']=','.join(deps);texts[m]=s
 for d in deps:visit(d)
for r in roots:visit(r['module'])
graph={m:[d for d in r['imports'].split(',') if d in rows] for m,r in rows.items()}
order=list(graphlib.TopologicalSorter(graph).static_order())
write('MANIFEST.tsv',[rows[m] for m in sorted(rows)],['module','rule','source_path','commit','sha256','imports'])
write('ORDER.tsv',[dict(sequence=i+1,module=m) for i,m in enumerate(order)],['sequence','module'])
write('SELECTION-FINDINGS.tsv',findings,['module','finding','status'])
conflicts=[];missing=[]
for m,r in rows.items():
 p=pathlib.Path(r['source_path'])
 if p.exists():
  if p.read_text()!=texts[m]:conflicts.append(m)
 else:missing.append(m)
print('snapshot',revision,'closure',len(rows),'existing path conflicts',conflicts,'missing sources',len(missing),'selection findings',len(findings))
print('DecoderQueryAccounting', 'present' if 'DecoderQueryAccounting' in rows else 'dropped')
print('shim', 'present' if 'AeneasFromResidualCompat' in rows else 'dropped')
if a.materialise:
 assert not conflicts,conflicts
 for m in missing:
  p=pathlib.Path(rows[m]['source_path']);p.parent.mkdir(parents=True,exist_ok=True);p.write_text(texts[m])
if a.stage:
 dest=pathlib.Path(a.stage);dest.mkdir();(dest/'src').mkdir()
 for m,s in texts.items():
  p=dest/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
 for name in ['MANIFEST.tsv','ROOTS.tsv','ORDER.tsv']:(dest/name).write_bytes((E/name).read_bytes())
 for name in git('ls-tree','-r','--name-only',revision,str(E/'lean')).decode().splitlines():
  if name.endswith('.lean'):(dest/'src'/pathlib.Path(name).name).write_text(show(revision,name))
 (dest/'tools').mkdir()
 for p in git('ls-tree','-r','--name-only',revision,str(E/'tools')).decode().splitlines():
  if p.endswith(('.py','.sh')):(dest/'tools'/pathlib.Path(p).name).write_text(show(revision,p))
 (dest/'SOURCE_REVISION').write_text(revision+'\n')
print('source rules',dict(collections.Counter(r['rule'] for r in rows.values())))
