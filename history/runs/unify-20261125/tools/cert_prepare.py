#!/usr/bin/env python3
"""Add the certificate selection from git objects; preserve the first walk."""
import argparse,collections,csv,graphlib,hashlib,io,json,pathlib,re,subprocess,sys
p=argparse.ArgumentParser();p.add_argument('--materialise',action='store_true');p.add_argument('--stage');p.add_argument('--revision',default='HEAD');a=p.parse_args()
sys.path.insert(0,str(pathlib.Path(__file__).parent));sys.argv=['prepare.py','library']
from prepare import clean,header
E=pathlib.Path('evidence/unify-20261125');SEL='3812eb406d8';PACK='931f76314fe'
def git(*args):return subprocess.check_output(['git',*args])
def show(c,f):return git('show',c+':'+str(f))
def table(b):return list(csv.DictReader(io.StringIO(b.decode() if isinstance(b,bytes) else b),delimiter='\t'))
def write(f,rows,fields=None):
 with (E/f).open('w') as out:
  w=csv.DictWriter(out,fields or list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
sha=lambda b:hashlib.sha256(b).hexdigest()
old=table(show('22aa5236f4d','artefact/selection/SELECTION.tsv'));new=table(show(SEL,'artefact/selection/SELECTION.tsv'))
oldmods={r['module'] for r in old};extra=[r for r in new if r['module'] not in oldmods];assert len(extra)==236
oldkey={(r['module'],r['from']):r for r in old};changes=[]
for r in new:
 q=oldkey.get((r['module'],r['from']))
 if q:
  assert all(q[k]==r[k] for k in ['source_path','commit','sha256']),r['module']
  if q['rule']!=r['rule']:changes.append(dict(module=r['module'],before=q['rule'],after=r['rule'],source_sha256=r['sha256']))
assert len(changes)==37
first=table((E/'MANIFEST.tsv').read_bytes());base={r['module']:r for r in first};ledger=table((E/'LEDGER.tsv').read_bytes())
accepted={(r['target'],r['source_sha256']) for r in ledger if r['exit']=='0'}
assert all((m,r['sha256']) in accepted for m,r in base.items())
lib={'Aeneas','AeneasMeta','Lake','Mathlib','Batteries','Aesop','Qq','Lean','Std','Init','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Cli'}
texts={};rows=[];missing=[];edges=[];pending=list(extra);initial={r['module'] for r in extra};selected={r['module']:r for r in new if r['rule']!='emission'};prereqs=[]
while pending:
 r=pending.pop(0)
 if r['module'] in texts:continue
 b=show(r['commit'],r['source_path']);assert sha(b)==r['sha256'],r['module'];texts[r['module']]=b
 deps=[m for line in clean(b.decode()).splitlines() if re.match(r'^\s*(public\s+)?import\s',line) for m in re.sub(r'^\s*(public\s+)?import\s+(?:all\s+)?','',line).split()]
 rows.append({**{k:r[k] for k in ['module','rule','source_path','commit','sha256']},'imports':','.join(deps)})
 for d in deps:
  kind='extension' if d in initial else 'first-walk accepted' if d in base else 'library' if d.split('.')[0] in lib else 'selected prerequisite; LEAD TO CONFIRM'
  edges.append(dict(module=r['module'],imported_module=d,binding=kind))
  if kind=='selected prerequisite; LEAD TO CONFIRM':
   if d not in prereqs:prereqs.append(d)
   if d not in selected:missing.append(d)
   elif d not in texts:pending.append(selected[d])
assert not missing,('MISSING IMPORTS BEFORE COMPILE',sorted(set(missing)))
by={r['module']:r for r in rows};order=list(graphlib.TopologicalSorter({m:[d for d in r['imports'].split(',') if d in by] for m,r in by.items()}).static_order())
write('MANIFEST-cert.tsv',sorted([r for r in rows if r['module'] in initial],key=lambda r:r['module']))
write('MANIFEST-cert-prereqs.tsv',sorted([r for r in rows if r['module'] not in initial],key=lambda r:r['module']))
write('ORDER-cert.tsv',[dict(sequence=i+1,module=m,role='certificate' if m in initial else 'selected prerequisite; LEAD TO CONFIRM') for i,m in enumerate(order)])
write('IMPORTS-cert.tsv',edges);write('RELABELS-cert.tsv',changes)
axi=table(show(PACK,'evidence/repro-20261124/instance/AXIOMS.tsv'));targets=table(show(PACK,'evidence/repro-20261124/instance/AUDIT-TARGETS.tsv'));targetset={(r['module'],r['constant']) for r in targets}
assert len(axi)==11
before=[];roots=[]
for r in axi:
 m=r['module'];n=r['theorem']
 root=m;decl=m
 from prepare import DECL
 hits=[k for k,b in texts.items() if any(match[2].split('.')[-1]==n.split('.')[-1] for match in DECL.finditer(clean(b.decode())))];assert len(hits)==1,(n,hits)
 decl=hits[0];source=by[decl]['source_path'];b=texts[decl];h=header(b.decode(),n.split('.')[-1])
 before.append(dict(environment='certificate',module=decl,headline=n,file=source,commit=PACK,sha256=sha(b),header=h,axioms='['+r['axioms']+']',axiom_record='evidence/repro-20261124/instance/AXIOMS.tsv',audit_run=r['audit_run'],packaged_source_revision=r['source_revision'],audit_root=root,audit_targets_member=str((root,n) in targetset).lower()))
 roots.append(dict(environment='certificate',module=root,headline=n,file=by[root]['source_path'],commit=PACK))
write('HEADLINES-BEFORE-cert.tsv',before);write('ROOTS-cert.tsv',roots)
seen=set()
def visit(m):
 if m in seen or m in base:return
 seen.add(m)
 for d in by[m]['imports'].split(','):
  if d in by:visit(d)
for r in roots:visit(r['module'])
# The selection extension includes all 236, even sources outside the nine root closures.
validation=dict(selection_commit=SEL,packaged_commit=PACK,table_rows=len(new),distinct_modules=len({r['module'] for r in new}),new_modules=len(initial),hashes_matched=sum(m in initial for m in texts),selected_prerequisites=sorted(prereqs),prerequisite_hashes_matched=len(texts)-len(initial),closure_discrepancy='LEAD CONFIRMED 25 November: compile all 51 additional selected soundness prerequisites exactly as pinned; keep 14 proposed relabels for selection owner',relabelled=len(changes),previous_sources_changed=0,imports_missing=missing,root_reachable_extension=len(seen & initial),first_walk_modules=len(base),first_manifest_sha256=sha((E/'MANIFEST.tsv').read_bytes()),first_order_sha256=sha((E/'ORDER.tsv').read_bytes()),first_ledger_sha256=sha((E/'LEDGER.tsv').read_bytes()))
(E/'VALIDATION-cert.json').write_text(json.dumps(validation,indent=2)+'\n')
if a.materialise:
 for r in rows:
  f=pathlib.Path(r['source_path']);b=texts[r['module']]
  if f.exists():assert f.read_bytes()==b,f
  else:f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
 audit=''.join('import '+m+'\n' for m in dict.fromkeys(r['module'] for r in roots))+'import Lean\n\n'
 for r in roots:audit+='#check '+r['headline']+'\n#print axioms '+r['headline']+'\n'
 (E/'lean/UnifyCertificateAudit.lean').write_text(audit)
if a.stage:
 rev=git('rev-parse',a.revision).decode().strip();dest=pathlib.Path(a.stage);dest.mkdir();(dest/'src').mkdir();(dest/'objects').mkdir();(dest/'receipts').mkdir();(dest/'tools').mkdir()
 for r in rows:
  b=show(rev,r['source_path']);assert sha(b)==r['sha256'];f=dest/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
 for f in git('ls-tree','-r','--name-only',rev,str(E/'lean')).decode().splitlines():
  if pathlib.Path(f).name.startswith('UnifyCert') and f.endswith('.lean'):(dest/'src'/pathlib.Path(f).name).write_bytes(show(rev,f))
 for name in ['MANIFEST-cert.tsv','MANIFEST-cert-prereqs.tsv','ORDER-cert.tsv','ROOTS-cert.tsv','VALIDATION-cert.json']:(dest/name).write_bytes(show(rev,E/name))
 for name in ['cert_target.sh','cert_launch.sh','cert_controller.py','receipt.py','target_guard.py','status.py']:(dest/'tools'/name).write_bytes(show(rev,E/'tools'/name))
 (dest/'SOURCE_REVISION').write_text(rev+'\n')
print(json.dumps(validation))
