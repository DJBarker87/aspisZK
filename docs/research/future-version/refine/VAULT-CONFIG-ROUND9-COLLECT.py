"""Compile-free collection of Round 9 receipts, statements, hashes and axiom audit."""
from pathlib import Path
import hashlib,json,re,subprocess
BASE=Path('docs/research/future-version'); OUT=BASE/'refine'
W='/home/dombarker/project-offloads/future-version-20261111'
HOST='dombarker@100.108.41.90'
def sha(b):return hashlib.sha256(b).hexdigest()
def git(*args):return subprocess.check_output(['git',*args])
metas=[]
for revision,attempt in [('4762d71141d','VAULT-CONFIG-r9-scope-01'),('253121e48e6','VAULT-CONFIG-r9-scope-02')]:
 source='docs/research/future-version/lean/refine/AspisVaultTransactionScope9.lean'
 metas.append({'module':'AspisVaultTransactionScope9','source':source,'source_revision':git('rev-parse',revision).decode().strip(),
 'source_sha256':sha(git('show',f'{revision}:{source}')),'attempt':attempt,
 'launch_command':f'test ! -e {W}/p0/HOLD && FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 300 bash {W}/p0/vault/round9-run.sh'})
modules={}
def visit(mod):
 if mod in modules:return
 p=BASE/'lean/refine'/(mod.replace('.','/')+'.lean')
 if not p.exists():return
 b=p.read_bytes(); modules[mod]={'source':str(p),'sha256':sha(b)}
 for line in b.decode().splitlines():
  if line.startswith('import '):
   for child in line[7:].split():visit(child)
visit('AspisVaultTransactionScope9')
request={'modules':modules,'attempts':[r['attempt'] for r in metas],'w':W}
remote='''
from pathlib import Path
import hashlib,json
request=json.loads(REQUEST);w=Path(request['w'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
base=':'.join([str(w/'state-rekey/objs-x21'),str(w/'p0/rekey/objs-x21'),str(w/'p0/vault/objs-x21'),(w/'x21env/env/lean_path_joint.txt').read_text().strip()])
roots=[Path(r) for r in base.split(':')]; deps={}
for mod,local in request['modules'].items():
 rel=mod.replace('.','/')
 # Lean resolves a nested module through the first root containing its top-level directory.
 if mod=='contracts.RuntimeCpi_S2TrustedSdkBorrow_signedCopySuccess':
  obj=w/'p0/vault/objs-x21'/(rel+'.olean')
 elif '/' in rel:
  root=next((r for r in roots if (r/rel.split('/')[0]).is_dir()),None)
  obj=root/(rel+'.olean') if root else None
  if obj and not obj.exists():obj=None
 else:obj=next((r/(rel+'.olean') for r in roots if (r/(rel+'.olean')).exists()),None)
 src=next((r/(rel+'.lean') for r in [w/'p0/vault',w/'state-rekey/src',w/'p0/rekey/src'] if (r/(rel+'.lean')).exists()),None)
 deps[mod]=dict(local,object=str(obj) if obj else None,object_sha256=sha(obj) if obj else None,
 host_source=str(src) if src else None,host_source_sha256=sha(src) if src else None,
 source_match=sha(src)==local['sha256'] if src else None)
receipts={}
for attempt in request['attempts']:
 d=w/'receipts'/attempt
 receipts[attempt]={p.name:p.read_text() for p in d.iterdir() if p.is_file()}
raw=[w/'pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2'/f for f in ['Funs.lean','Types.lean']]
raw += [w/'x7/runs/cand-ad4956469732/verifier/aeneas/raw/AspisX1'/f for f in ['Funs.lean','Types.lean']]
raw += [w/'x21env/env/lean_path_joint.txt']
programs={str(p.relative_to(w/'x21env/joint/out')):sha(p) for p in (w/'x21env/joint/out').rglob('*') if p.is_file()}
print(json.dumps({'LEAN_PATH':base,'dependencies':deps,'receipts':receipts,'raw_sources':{str(p):sha(p) for p in raw},'sealed_program_objects':programs,
 'lane_bytes':sum(p.stat().st_size for p in (w/'p0/vault').rglob('*') if p.is_file())}))
'''.replace('REQUEST',repr(json.dumps(request)))
r=subprocess.run(['ssh','-o','BatchMode=yes',HOST,'python3','-'],input=remote,text=True,capture_output=True,check=True)
data=json.loads(r.stdout)
guard=json.loads((OUT/'REKEY-X21-20261117-round6/FINAL-GUARD.json').read_text())
assert all(data['sealed_program_objects'].get(k)==v for k,v in guard['sealed_program_objects_verified'].items())
verified=[]
for row in guard['accepted_source_objects_verified']+guard['read_only_state_objects_verified']:
 if row['module'] in data['dependencies']:
  actual=data['dependencies'][row['module']]
  assert actual['sha256']==row['source_sha256'],row['module']
  assert actual['object_sha256']==row['object_sha256'],row['module']
  verified.append(row)
data['rekey_guard_comparison']={'record':'REKEY-X21-20261117-round6/FINAL-GUARD.json','sealed_file_count':len(guard['sealed_program_objects_verified']),'source_object_pairs':verified,'result':'all compared pairs match'}
reuse7=json.loads((OUT/'VAULT-CONFIG-ROUND8-REUSE.json').read_text())
reused7=[]
for mod,old in reuse7['dependencies'].items():
 if mod in data['dependencies']:
  new=data['dependencies'][mod]
  assert old['sha256']==new['sha256'],mod
  assert old['object_sha256']==new['object_sha256'],mod
  reused7.append(mod)
data['round8_reuse']={'record':'VAULT-CONFIG-ROUND8-REUSE.json','unchanged_source_objects':reused7,'selected_receipts':reuse7['round7_reuse']['selected_receipts']}
attempts=[]
for meta in metas:
 receipt=data['receipts'][meta['attempt']]
 b=git('show',f"{meta['source_revision']}:{meta['source']}")
 assert sha(b)==meta['source_sha256']
 stdout=receipt.get('stdout.log','')
 path=stdout.splitlines()[0] if stdout else data['LEAN_PATH']
 assert path==data['LEAN_PATH']
 attempts.append(dict(meta,exit=int(receipt['exit'].strip()),LEAN_PATH=path,
  lean_command=f"lean -j1 -M7000 -DElab.async=false -R {W}/p0/vault -o {W}/p0/vault/objs-x21/{meta['module'].replace('.', '/')}.olean {W}/p0/vault/{meta['module'].replace('.', '/')}.lean",
  receipt_root=W+'/receipts/'+meta['attempt'],receipt=receipt))
(OUT/'VAULT-CONFIG-ROUND9-COMPILES.json').write_text(json.dumps(attempts,indent=2)+'\n')
(OUT/'VAULT-CONFIG-ROUND9-REUSE.json').write_text(json.dumps({k:v for k,v in data.items() if k!='receipts'},indent=2)+'\n')
finals=[a for a in attempts if a['attempt']=='VAULT-CONFIG-r9-scope-02']
assert len(finals)==1 and all(a['exit']==0 for a in finals)
sets={}
for a in finals:
 for name,values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",a['receipt']['stdout.log']):
  sets[name]=re.split(r',\s*',values.strip())
accepted=json.loads((OUT/'REKEY-X21-20261117-round6/AXIOMS.json').read_text())
lookup={x['axiom']:x for x in accepted['external_axioms']}
# Four dispatcher-only external declarations are not in the previous lane closure.
import gzip
extra_path='evidence/aspis-extraction-20261112/x21-env/round2/joint/src/AspisX2/FunsExternal.lean.gz'
extra_lines=gzip.decompress(git('show','HEAD:'+extra_path)).decode().splitlines()
trust_path='docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv'
trust_lines=git('show','research:'+trust_path).decode().splitlines()
for name,ln,tl in [
 ('AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq',41,3),
 ('AspisX2.processor.runtime_stack_height_v1',575,66),
 ('AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get',499,57),
 ('AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT',297,30)]:
 assert extra_lines[ln-1].startswith('axiom '+name.removeprefix('AspisX2.'))
 row=trust_lines[tl-1].split('\t')
 lookup[name]={'axiom':name,'external_source':extra_path,'line':ln,'rust_path':row[0],
  'trust_rows':[{'trust_map':'research:'+trust_path,'trust_map_line':tl,'row_text':trust_lines[tl-1],'trust_row':row[3]}]}

logical={'propext','Classical.choice','Quot.sound'}
all_axioms=set().union(*(set(v) for v in sets.values()))
unknown=sorted(all_axioms-logical-set(lookup))
audit={'theorems_and_boundary_definition':sets,'logical_axioms':sorted(all_axioms&logical),'external_axioms':[lookup[a] for a in sorted(all_axioms-logical) if a in lookup],
 'unmapped_or_forbidden':unknown,'attribution':'Existing closure names reuse accepted REKEY-X21-20261117-round6/AXIOMS.json. Four dispatcher-only names are checked directly against the sealed X21 FunsExternal source and exact trust-map rows. No external behavioural contract is asserted by these classification/structural theorems; final stdout is in COMPILES.'}
(OUT/'VAULT-CONFIG-ROUND9-AXIOMS.json').write_text(json.dumps(audit,indent=2)+'\n')
text='# Round 9 complete statements and final axioms\n\nStatus: target not yet established. Numbered source is authoritative where the pretty-printer elides terms.\n'
for a in finals:
 p=Path(a['source']);text+='\n## '+a['module']+'\n\n```lean\n'+'\n'.join(f'{i:4} {line}' for i,line in enumerate(p.read_text().splitlines(),1))+'\n```\n\n```text\n'+a['receipt']['stdout.log']+'\n```\n'
(OUT/'VAULT-CONFIG-ROUND9-STATEMENTS.md').write_text(text)
print(json.dumps({'modules':len(modules),'axiom_sets':len(sets),'unknown':unknown,'source_mismatches':[m for m,d in data['dependencies'].items() if d['source_match'] is False],
 'missing_objects':[m for m,d in data['dependencies'].items() if not d['object']], 'compiles':len(attempts),'finals':len(finals),'lane_bytes':data['lane_bytes']},indent=2))
assert not unknown
