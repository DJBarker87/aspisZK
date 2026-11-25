#!/usr/bin/env python3
"""Lean dependency-mode evidence, including roots whose elaboration is blocked."""
import argparse,csv,hashlib,json,os,pathlib,re,subprocess
E=pathlib.Path('evidence/unify-20261125')
def table(path):return list(csv.DictReader(path.open(),delimiter='\t'))
def write(path,rows,fields):
 with path.open('w') as f:
  w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
def run(mode):
 w=pathlib.Path(os.environ['W']);p=w/'receipts'/os.environ['QUERY_RUN']
 rows=table(w/('codec-inputs/BEFORE.tsv' if mode=='before' else 'MANIFEST.tsv'))
 files=[]
 for r in rows:
  f=w/r.get('path','src/'+r['module'].replace('.','/')+'.lean')
  assert hashlib.sha256(f.read_bytes()).hexdigest()==r['sha256'],r['module'];files.append(str(f))
 command=['lake','env','env','LEAN_PATH='+os.environ['LEAN_PATH'],'lean','-j1','-M5000','-DElab.async=false','--deps','--deps-json','--stdin']
 with (p/'raw').open('w') as out,(p/'errors').open('w') as err:
  result=subprocess.run(command,input='\n'.join(files)+'\n',text=True,stdout=out,stderr=err)
 assert result.returncode==0,('dependency mode failed',result.returncode)
 data=json.loads((p/'raw').read_text());results=data['imports'];assert len(results)==len(rows)
 portable=[]
 for r,result in zip(rows,results):
  assert not result.get('errors'),(r['module'],result.get('errors'))
  header=result.get('result?') or result.get('result');assert header is not None,result
  portable.append(dict(module=r['module'],sha256=r['sha256'],imports=header['imports'],isModule=header['isModule']))
 (p/'imports.json').write_text(json.dumps(dict(mode=mode,modules=portable))+'\n')
def receipt(mode):
 w=pathlib.Path(os.environ['W']);p=w/'receipts'/os.environ['QUERY_RUN'];values=(p/'time').read_text().splitlines()[-1].split('\t')
 r=dict(run=os.environ['QUERY_RUN'],target='CODEC_'+mode.upper()+'_DEPS',exit=int(os.environ['QUERY_EXIT']),wall_seconds=values[0],peak_rss_kib=values[1],swap=values[2],source_revision=(w/'SOURCE_REVISION').read_text().strip(),source_sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),command='turn.sh; systemd-run --user --scope MemoryHigh=5G MemoryMax=6G MemorySwapMax=0 python3 $W/tools/deps_query.py run '+mode+'; lake env lean -j1 -M5000 -DElab.async=false --deps --deps-json --stdin (source file list)')
 (p/'result.json').write_text(json.dumps(r)+'\n')
def collect(paths):
 graphs={};details=[]
 for path in paths:
  data=json.loads(pathlib.Path(path).read_text());mode=data['mode'];graph={r['module']:r for r in data['modules']};graphs[mode]=graph
  for m,r in graph.items():details.append(dict(environment=mode,module=m,sha256=r['sha256'],is_module=str(r['isModule']).lower(),imports=json.dumps(r['imports'],sort_keys=True)))
 write(E/'CODEC-DEPENDENCIES.tsv',details,['environment','module','sha256','is_module','imports'])
 if 'selected' in graphs:
  manifest={r['module']:r for r in table(E/'MANIFEST.tsv')};order={r['module']:int(r['sequence']) for r in table(E/'ORDER.tsv')};graph=graphs['selected']
  libraries={'Aeneas','AeneasMeta','Lake','Mathlib','Batteries','Aesop','Qq','Lean','Std','Init','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Cli'}
  missing=[];omitted=[];late=[]
  for m,r in graph.items():
   assert r['sha256']==manifest[m]['sha256'],('source hash changed since query',m)
   for i in r['imports']:
    n=i['module']
    if n.split('.')[0] in libraries:continue
    if n not in manifest:missing.append((m,n))
    else:
     if n not in manifest[m]['imports'].split(','):omitted.append((m,n))
     if order[n]>=order[m]:late.append((m,n))
  assert not missing and not omitted and not late,(missing,omitted,late)
  checks=table(E/'STAGING-CHECK.tsv');fields=list(checks[0])+['missing_dependency_edges','out_of_order_edges']
  checks=[r for r in checks if 'deps_query.py' not in r['command']]
  receipt=next(r for r in reversed(table(E/'LEDGER.tsv')) if r['target']=='CODEC_SELECTED_DEPS' and r['exit']=='0')
  checks.append(dict(revision=receipt['source_revision'],modules=len(graph),hash_mismatches=0,missing_sources=0,selection_fallbacks=0,missing_dependency_edges=0,out_of_order_edges=0,command='python3 evidence/unify-20261125/tools/deps_query.py collect BEFORE_PORTABLE_RESULT SELECTED_PORTABLE_RESULT'))
  write(E/'STAGING-CHECK.tsv',checks,list(dict.fromkeys(fields)))
  extras=['HonestRowStarts','flatten_bound','verifier_starts_le_33','recorded_starts_le'];uses={n:[] for n in extras}
  for m,r in manifest.items():
   source=pathlib.Path(r['source_path']).read_bytes();assert hashlib.sha256(source).hexdigest()==r['sha256'],m
   for name in extras:
    if re.search(r'\b'+name+r'\b',source.decode()):uses[name].append(m)
  restrictions=[r for r in table(E/'RESTRICTIONS.tsv') if not r['check'].startswith('decoder_extra_')]
  restrictions.extend(dict(check='decoder_extra_'+n,result=len(uses[n]),scope='all '+str(len(manifest))+' selected source hashes checked; exact token occurrences: '+','.join(uses[n])) for n in extras)
  write(E/'RESTRICTIONS.tsv',restrictions,['check','result','scope'])
 roots=table(E/'ROOTS.tsv');targets=['PublicCodecAgreement','R1PublicCodecAgreement'];rows=[]
 for mode,graph in graphs.items():
  for r in roots:
   if mode=='before' and r['environment']!='code':continue
   chains={r['module']:[r['module']]};todo=[r['module']]
   while todo:
    m=todo.pop(0)
    for d in graph.get(m,{}).get('imports',[]):
     n=d['module']
     if n not in chains:chains[n]=chains[m]+[n];todo.append(n)
   for target in targets:
    for parent,child in zip(chains.get(target,[]),chains.get(target,[])[1:]):
     edge=next(i for i in graph[parent]['imports'] if i['module']==child)
     assert edge['isExported'] or parent==r['module'],('nonexported edge on codec chain',parent,child)
   rows.append(dict(environment=('code-before' if mode=='before' else 'unified-'+r['environment']),root=r['module'],headline=r['headline'],complete='true',public_codec=str(targets[0] in chains).lower(),r1_codec=str(targets[1] in chains).lower(),both=str(all(m in chains for m in targets)).lower(),public_chain=' -> '.join(chains.get(targets[0],[])),r1_chain=' -> '.join(chains.get(targets[1],[])),missing_objects='',method='Lean --deps --deps-json compiler import parser; source hashes checked'))
 write(E/'CODEC-IMPORTS.tsv',rows,list(rows[0]))
 if any(r['environment'].startswith('unified-') and r['both']=='true' for r in rows):
  manifest={r['module']:r for r in table(E/'MANIFEST.tsv')};forks=table(E/'FORKS.tsv')
  texts={m:subprocess.check_output(['git','show','HEAD:'+manifest[m]['source_path']],text=True) for m in targets}
  for leaf in ['u64_emit_eq_index_encode','encode_toPublic_eq_wire_encode','toPublic_wireOK']:
   status='FORK; duplicate public theorem jointly reachable by compiler --deps; LEAD TO CONFIRM; no rename'
   name='AspisR1.PublicCodecAgreement.'+leaf
   if not any(x['module']==targets[0] and x['declaration']==name and x['status']==status for x in forks):
    forks.append(dict(module=targets[0],environment='unified compiler dependencies',declaration=name,privacy_text=targets[0]+'\n'+texts[targets[0]],selected_text=targets[1]+'\n'+texts[targets[1]],status=status))
  write(E/'FORKS.tsv',forks,['module','environment','declaration','privacy_text','selected_text','status'])
 print(json.dumps(dict(roots=len(rows),both=sum(r['both']=='true' for r in rows),unexported_project_edges=sum(not i['isExported'] and i['module'] in graph for graph in graphs.values() for r in graph.values() for i in r['imports']))))
p=argparse.ArgumentParser();p.add_argument('action',choices=['run','receipt','collect']);p.add_argument('args',nargs='+');a=p.parse_args()
if a.action=='run':run(a.args[0])
elif a.action=='receipt':receipt(a.args[0])
else:collect(a.args)
