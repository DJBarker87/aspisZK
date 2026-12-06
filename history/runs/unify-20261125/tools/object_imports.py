#!/usr/bin/env python3
"""Portable actual-object import closure and duplicate-theorem evidence."""
import argparse,csv,hashlib,json,os,pathlib,subprocess
E=pathlib.Path('evidence/unify-20261125')
def write(path,rows,fields):
 with path.open('w') as f:
  w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
def table(path):return list(csv.DictReader(path.open(),delimiter='\t'))
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def receipt():
 w=pathlib.Path(os.environ['W']);p=w/'receipts'/os.environ['AUDIT_RUN']
 values=(p/'time').read_text().splitlines()[-1].split('\t')
 r=dict(run=os.environ['AUDIT_RUN'],target='UnifyObjectImports',exit=int(os.environ['AUDIT_EXIT']),wall_seconds=values[0],peak_rss_kib=values[1],swap=values[2],source_revision=os.environ['AUDIT_REVISION'],source_sha256=digest(w/'src/UnifyObjectImports.lean'),command='turn.sh; systemd-run --user --scope MemoryHigh=5G MemoryMax=6G MemorySwapMax=0 lake env lean -j1 -M5000 -DElab.async=false --run $W/src/UnifyObjectImports.lean $W/objects $OBJECT_ORDER')
 (p/'result.json').write_text(json.dumps(r)+'\n')
def collect(output):
 objects={r['module']:r for line in pathlib.Path(output).read_text().splitlines() if line.startswith('{') for r in [json.loads(line)]}
 ledger=table(E/'LEDGER.tsv');accepted={r['target']:r for r in ledger if r['exit']=='0'}
 roots=table(E/'ROOTS.tsv');manifest={r['module']:r for r in table(E/'MANIFEST.tsv')};targets=['PublicCodecAgreement','R1PublicCodecAgreement'];rows=[]
 for m,o in objects.items():
  if o.get('available'):
   assert m in accepted and accepted[m]['source_sha256']==manifest[m]['sha256'],('unbound object',m)
 def walk(root):
  pending=[root];chains={root:[root]};missing=[]
  while pending:
   m=pending.pop(0)
   if m not in manifest:continue
   if not objects.get(m,{}).get('available'):missing.append(m);continue
   for d in objects[m]['imports']:
    if d not in chains:chains[d]=chains[m]+[d];pending.append(d)
  return chains,missing
 for r in roots:
  chains,missing=walk(r['module'])
  rows.append(dict(environment=r['environment'],root=r['module'],headline=r['headline'],complete=str(not missing).lower(),public_codec=str(targets[0] in chains).lower(),r1_codec=str(targets[1] in chains).lower(),both=str(all(m in chains for m in targets)).lower(),public_chain=' -> '.join(chains.get(targets[0],[])),r1_chain=' -> '.join(chains.get(targets[1],[])),missing_objects=','.join(sorted(missing)),method='Lean.readModuleData .olean imports'))
 if (E/'CODEC-DEPENDENCIES.tsv').exists():
  selected={r['module']:json.loads(r['imports']) for r in table(E/'CODEC-DEPENDENCIES.tsv') if r['environment']=='selected'}
  comparisons=[]
  for m,o in objects.items():
   if o.get('available'):
    parser=[i['module'] for i in selected[m]]
    comparisons.append(dict(module=m,sha256=manifest[m]['sha256'],object_imports=','.join(o['imports']),compiler_imports=','.join(parser),same_imports=str(o['imports']==parser).lower()))
  write(E/'CODEC-OBJECT-CHECK.tsv',comparisons,['module','sha256','object_imports','compiler_imports','same_imports'])
 else:write(E/'CODEC-IMPORTS.tsv',rows,list(rows[0]))
 declaration_rows=[]
 for m in targets:
  o=objects.get(m,{})
  for c in o.get('codec_constants',[]):
   declaration_rows.append(dict(module=m,source_path=manifest[m]['source_path'],sha256=manifest[m]['sha256'],**c))
 # Test the pinned importer's theorem-duplicate guards on actual object data.
 for r in declaration_rows:
  other=next((x for x in declaration_rows if x['name']==r['name'] and x['module']!=r['module']),None)
  r['matching_other_module']=other['module'] if other else ''
  r['same_type_levels_all']=str(bool(other) and all(r[k]==other[k] for k in ['name','type','levels','all']) and r['kind']==other['kind']=='theorem').lower()
 # Keep lists as explicit JSON strings in the consolidated table.
 for r in declaration_rows:
  for k in ['levels','all']:r[k]=json.dumps(r[k])
 write(E/'CODEC-DECLARATIONS.tsv',declaration_rows,['module','source_path','sha256','name','kind','type','levels','all','matching_other_module','same_type_levels_all'])
 if any(r['complete']=='true' and r['both']=='true' for r in rows):
  forks=table(E/'FORKS.tsv')
  texts={m:subprocess.check_output(['git','show',accepted[m]['source_revision']+':'+manifest[m]['source_path']],text=True) for m in targets}
  for r in declaration_rows:
   if r['module']!=targets[0] or not r['matching_other_module']:continue
   status='FORK; duplicate public theorem jointly reachable in actual object imports; LEAD TO CONFIRM; no rename'
   if not any(x['module']==targets[0] and x['declaration']==r['name'] and x['status']==status for x in forks):
    forks.append(dict(module=targets[0],environment='unified actual objects',declaration=r['name'],privacy_text=targets[0]+'\n'+texts[targets[0]],selected_text=targets[1]+'\n'+texts[targets[1]],status=status))
  write(E/'FORKS.tsv',forks,['module','environment','declaration','privacy_text','selected_text','status'])
 print(json.dumps(dict(roots=len(rows),complete=sum(r['complete']=='true' for r in rows),both=sum(r['both']=='true' for r in rows),codec_objects=[m for m in targets if objects.get(m,{}).get('available')])))
p=argparse.ArgumentParser();p.add_argument('mode',choices=['receipt','collect']);p.add_argument('output',nargs='?');a=p.parse_args()
if a.mode=='receipt':receipt()
else:collect(a.output)
