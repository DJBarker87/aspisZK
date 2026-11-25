#!/usr/bin/env python3
"""Stage selected git blobs. --diagnostic continues only to report all blockers."""
import argparse, csv, hashlib, io, json, pathlib, subprocess, sys
M='docs/research/future-version/refine/manifest-soundness/x20-rr-ksc-final-resolution.json'
S='artefact/selection/SELECTION.tsv'
p=argparse.ArgumentParser(); p.add_argument('--source-commit',required=True); p.add_argument('--work',required=True); p.add_argument('--diagnostic',action='store_true'); a=p.parse_args()
w=pathlib.Path(a.work).resolve(); w.mkdir(parents=True,exist_ok=True)
if any(w.iterdir()): sys.exit('WORK must be empty')
def git(path): return subprocess.check_output(['git','show',a.source_commit+':'+path])
revision=subprocess.check_output(['git','rev-parse',a.source_commit+'^{commit}'],text=True).strip()
m=json.loads(git(M)); sel={}
for r in csv.DictReader(io.StringIO(git(S).decode()),delimiter='\t'): sel.setdefault(r['module'],[]).append(r)
project=[x for x in m['modules'] if x.get('canonical_source_path')]; errors=[]; rows=[]
for x in project:
 n=x['module']; choices=sel.get(n,[])
 matching=[r for r in choices if (x['canonical_source_path'],x['sha256'])==(r['tip_path'],r['sha256'])]
 if not matching and n not in ('AspisX1.Funs','AspisX1.Types'): errors.append({'module':n,'error':'manifest/selection disagreement'})
 if not choices: errors.append({'module':n,'error':'missing selection'})
 rows.append({'module':n,'path':x['canonical_source_path'],'sha256':x['sha256']})
(w/'disagreements.json').write_text(json.dumps(errors,indent=2)+'\n')
(w/'metadata.json').write_text(json.dumps({'commit':revision,'manifest':M,'selection':S,'project_count':len(project),'base_manifest_modules':[x['module'] for x in m['modules'] if not x.get('canonical_source_path')],'diagnostic':a.diagnostic},indent=2)+'\n')
if errors and not a.diagnostic: sys.exit(f'STOP: {len(errors)} disagreements; see {w}/disagreements.json')
reads={M,S}; failures=[]
for i,r in enumerate(rows):
 try:
  data=git(r['path']); reads.add(r['path']); h=hashlib.sha256(data).hexdigest()
  if h!=r['sha256']: raise ValueError('sha256 mismatch: '+h)
  dest=w/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean'); dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(data)
 except Exception as e: failures.append({'module':r['module'],'error':str(e)})
(w/'selection.json').write_text(json.dumps(rows,indent=2)+'\n'); (w/'stage-errors.json').write_text(json.dumps(failures,indent=2)+'\n'); (w/'READ-PATHS.txt').write_text('\n'.join(sorted(reads))+'\n')
print('project',len(project),'staged',len(rows)-len(failures),'disagreements',len(errors),'stage errors',len(failures))
if failures or errors: sys.exit(1)
