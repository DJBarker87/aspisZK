#!/usr/bin/env python3
"""Stage selected git objects once, validate hashes, and materialise missing sources."""
import csv,hashlib,io,pathlib,subprocess,sys,re,graphlib,collections
sys.path.insert(0,str(pathlib.Path(__file__).parent))
sys.argv=['prepare.py','library']
from prepare import E,show,git,table,write,sha,clean,CODE,COMPOSE,SPEC,man
roots=table((E/'ROOTS.tsv').read_text())
selection=collections.defaultdict(list)
for r in table(pathlib.Path('artefact/selection/SELECTION.tsv').read_text()):selection[r['module']].append(r)
fallback={}
for env,c in [('code',CODE),('compose',COMPOSE)]:
 for r in man[env]:fallback.setdefault(r['module'],dict(module=r['module'],rule='LEAD TO CONFIRM',source_path=r.get('candidate_source',r.get('selected_source')),commit=c,sha256=r['sha256']))
for p in git('ls-tree','-r','--name-only',SPEC,'lean/').decode().splitlines():
 if p.endswith('.lean'):fallback.setdefault(p[5:-5].replace('/','.'),dict(module=p[5:-5].replace('/','.'),rule='LEAD TO CONFIRM',source_path=p,commit=SPEC,sha256=sha(show(SPEC,p))))
lib={'Aeneas','AeneasMeta','Lake','Mathlib','Batteries','Aesop','Qq','Lean','Std','Init','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Cli'}
def imports(s):
 return [m for line in clean(s).splitlines() if re.match(r'^\s*(public\s+)?import\s',line) for m in re.sub(r'^\s*(public\s+)?import\s+(?:all\s+)?','',line).split()]
rows={};texts={};findings=[]
def visit(m):
 if m in rows or m.split('.')[0] in lib:return
 candidates=selection.get(m,[])
 if m.startswith('ProverAspis.'):
  q=fallback[m].copy();q['rule']='emission'
 elif len(candidates)==1 and candidates[0]['source_path']:q=candidates[0].copy()
 else:
  if m not in fallback:raise ValueError('missing source '+m)
  q=fallback[m].copy();findings.append(dict(module=m,finding='missing or multiple selection sources; privacy fallback',status='LEAD TO CONFIRM'))
 s=show(q['commit'],q['source_path']);assert sha(s)==q['sha256'],m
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
print('closure',len(rows),'existing path conflicts',conflicts,'missing sources',len(missing),'selection findings',len(findings))
print('DecoderQueryAccounting', 'present' if 'DecoderQueryAccounting' in rows else 'dropped')
print('shim', 'present' if 'AeneasFromResidualCompat' in rows else 'dropped')
if '--materialise' in sys.orig_argv:
 assert not conflicts,conflicts
 for m in missing:
  p=pathlib.Path(rows[m]['source_path']);p.parent.mkdir(parents=True,exist_ok=True);p.write_text(texts[m])
if len(sys.orig_argv)>1 and '--stage' in sys.orig_argv:
 dest=pathlib.Path(sys.orig_argv[-1]);dest.mkdir();(dest/'src').mkdir()
 for m,s in texts.items():
  p=dest/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
 for p in E.glob('*.tsv'):
  if p.name in ['MANIFEST.tsv','ROOTS.tsv','ORDER.tsv']:(dest/p.name).write_bytes(p.read_bytes())
print('source rules',dict(collections.Counter(r['rule'] for r in rows.values())))
