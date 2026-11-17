"""Collect focused X21 receipts and hash-check reuse; never compile/replay."""
from pathlib import Path
import hashlib,json,re,subprocess
B=Path('docs/research/future-version'); S=B/'lean/refine'; O=B/'refine'
W='/home/dombarker/project-offloads/future-version-20261111'; H='dombarker@100.108.41.90'
def sha(b): return hashlib.sha256(b).hexdigest()
def git(*a): return subprocess.check_output(['git',*a]).decode().strip()
mods=['AspisVaultRootSequence13','AspisVaultInitialLive13','AspisVaultCommittedRoots13',
 'AspisVaultTransactionSequence13','contracts/RUNTIME_CUSTODY21_preprocess13']
steps=[('root-01',mods[0]),('initial-01',mods[1]),('initial-02',mods[1]),
 ('roots-01',mods[2]),('transactions-01',mods[3]),('preprocess-01',mods[4])]
# Local refinement import closure; imported library objects remain sealed X21.
closure={}
def walk(mod):
 p=S/(mod.replace('.','/')+'.lean')
 if not p.exists() or mod in closure:return
 closure[mod]={'source':str(p),'source_sha256':sha(p.read_bytes())}
 for dep in re.findall(r'^import\s+(\S+)',p.read_text(),re.M):walk(dep)
for m in mods:walk(m.replace('/','.'))
old={'dependencies':{}}
for prior_round in [11,12]:
 old['dependencies'].update(json.loads((O/f'VAULT-CONFIG-ROUND{prior_round}-REUSE.json').read_text())['dependencies'])
request={'w':W,'attempts':['VAULT-CONFIG-r13-'+x for x,_ in steps],
 'modules':list(closure),'old':{m:v for m,v in old['dependencies'].items() if m in closure}}
remote='''
from pathlib import Path
import json,hashlib
r=json.loads(REQUEST);w=Path(r['w'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
roots=[w/'state-rekey/objs-x21',w/'p0/rekey/objs-x21',w/'p0/vault/objs-x21']+[Path(p) for p in (w/'x21env/env/lean_path_joint.txt').read_text().strip().split(':')]
deps={}
for m in r['modules']:
 rel=m.replace('.','/')
 obj=next((p/(rel+'.olean') for p in roots if (p/(rel+'.olean')).exists()),None)
 v={'resolved_object':str(obj),'object_sha256':sha(obj) if obj else None}
 prior=r['old'].get(m,{})
 src=Path(prior.get('host_source') or '/nonexistent')
 if not src.exists():src=w/'p0/vault'/(rel+'.lean')
 if src.exists():v.update(host_source=str(src),host_source_sha256=sha(src))
 deps[m]=v
raw=[w/'pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2'/n for n in ['Funs.lean','Types.lean']]
raw += [w/'x7/runs/cand-ad4956469732/verifier/aeneas/raw/AspisX1'/n for n in ['Funs.lean','Types.lean']]
print(json.dumps({'LEAN_PATH':':'.join(map(str,roots)),'dependencies':deps,
 'receipts':{a:{p.name:p.read_text() for p in (w/'receipts'/a).iterdir() if p.is_file()} for a in r['attempts']},
 'raw_sources':{str(p):sha(p) for p in raw},
 'sealed_program_objects':{str(p.relative_to(w/'x21env/joint/out')):sha(p) for p in (w/'x21env/joint/out').rglob('*') if p.is_file()},
 'lane_bytes':sum(p.stat().st_size for p in (w/'p0/vault').rglob('*') if p.is_file())}))
'''.replace('REQUEST',repr(json.dumps(request)))
r=subprocess.run(['ssh','-o','BatchMode=yes',H,'python3','-'],input=remote,text=True,capture_output=True)
if r.returncode: raise RuntimeError(r.stderr)
d=json.loads(r.stdout)
assert d['raw_sources']==json.loads((O/'VAULT-CONFIG-ROUND12-REUSE.json').read_text())['raw_sources']
guard=json.loads((O/'REKEY-X21-20261117-round6/FINAL-GUARD.json').read_text())
assert all(d['sealed_program_objects'][k]==v for k,v in guard['sealed_program_objects_verified'].items())
for m,v in closure.items():
 v.update(d['dependencies'][m]); assert v['object_sha256'],m
 if 'host_source_sha256' in v:assert v['host_source_sha256']==v['source_sha256'],m
 if m in old['dependencies']:
  prior=old['dependencies'][m]
  assert v['source_sha256']==prior.get('source_sha256',prior.get('sha256')) and v['object_sha256']==prior['object_sha256'],m
  v['reused_evidence']='VAULT-CONFIG-ROUND11/12-REUSE.json (accepted X21 transitive receipts)'
 else:
  prior11=[x for x in json.loads((O/'VAULT-CONFIG-ROUND11-COMPILES.json').read_text())
    if x['module']==m and x['source_sha256']==v['source_sha256'] and x['exit']==0
    and 'sorryAx' not in json.dumps(x)]
  if prior11:
   v['reused_evidence']='Round 11 accepted exact-source focused receipt; resolved object freshly fingerprinted (no prior object fingerprint in that receipt)'
   v['accepted_receipt']=prior11[-1]['receipt_root']
  else:
   assert m in [x.replace('/','.') for x in mods],m
   v['reused_evidence']='Round 13 new focused receipts'
# Preserve every failed attempt; only exact final hashes with clean audits count.
entries=[]
for step,mod in steps:
 attempt='VAULT-CONFIG-r13-'+step;rec=d['receipts'][attempt];p=S/(mod+'.lean')
 h=re.search(r'^([0-9a-f]{64})  ',rec['stdout.log'],re.M).group(1)
 rev=None
 for candidate in git('log','--format=%H','--',str(p)).splitlines():
  content=subprocess.check_output(['git','show',candidate+':'+str(p)])
  if sha(content)==h:rev=candidate;break
 entry={'attempt':attempt,'module':mod.replace('/','.'),'source':str(p),
  'source_sha256':h,'source_revision':rev or 'NO MATCHING COMMITTED SOURCE (not accepted as final)',
  'exit':int(rec['exit']),'LEAN_PATH':d['LEAN_PATH'],'receipt_root':W+'/receipts/'+attempt,
  'launch_command':f'test ! -e {W}/p0/HOLD && FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} {300 if mod=='AspisVaultPoolSource12' else 180} bash {W}/p0/vault/round12-module.sh {mod}',
  'command':rec['argv.txt'].strip(), 'receipt':rec}
 entry['lean_command']=f'/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R {W}/p0/vault -o {W}/p0/vault/objs-x21/{mod}.olean {W}/p0/vault/{mod}.lean'
 entries.append(entry)
final=[]
for mod in mods:
 h=sha((S/(mod+'.lean')).read_bytes())
 found=[x for x in entries if x['module']==mod.replace('/','.') and x['source_sha256']==h and x['exit']==0]
 assert found,mod
 x=found[-1];assert 'sorryAx' not in x['receipt']['stdout.log'];final.append(x)
sets={n:re.split(r',\s*',a.strip()) for x in final for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",x['receipt']['stdout.log'])}
externals={}
for prior_round in [8,9,11,12]:
 lookup=json.loads((O/f'VAULT-CONFIG-ROUND{prior_round}-AXIOMS.json').read_text())
 externals.update({x['axiom']:x for x in lookup['external_axioms']})
for canonical,row in list(externals.items()):
 if canonical.startswith('AspisX2.'):
  alias=canonical[len('AspisX2.'):]
  externals.setdefault(alias,dict(row,axiom=alias,canonical_axiom=canonical))
used=set().union(*(set(v) for v in sets.values()))-{'propext','Classical.choice','Quot.sound'}
assert used<=set(externals),used-set(externals)
(O/'VAULT-CONFIG-ROUND13-COMPILES.json').write_text(json.dumps(entries,indent=2)+'\n')
(O/'VAULT-CONFIG-ROUND13-AXIOMS.json').write_text(json.dumps({'audits':sets,'external_axioms':[externals[x] for x in sorted(used)],'unmapped_or_forbidden':[]},indent=2)+'\n')
d.pop('receipts');d['dependencies']=closure
d['guard']='All sealed program objects match REKEY-X21-20261117-round6/FINAL-GUARD.json'
d['reuse']='No full regression. Accepted round 12 transitive source/object/receipt chain reused; all located local source and resolved object hashes freshly checked.'
(O/'VAULT-CONFIG-ROUND13-REUSE.json').write_text(json.dumps(d,indent=2)+'\n')
s='# Round 13 full sources, statements, hypotheses and final axiom audits\n'
for x in final:
 p=Path(x['source']);s+='\n## '+str(p)+'\n\n```lean\n'+'\n'.join(f'{i:4} {l}' for i,l in enumerate(p.read_text().splitlines(),1))+'\n```\n\n```text\n'+x['receipt']['stdout.log']+'\n```\n'
(O/'VAULT-CONFIG-ROUND13-STATEMENTS.md').write_text(s)
print(json.dumps({'finals':len(final),'audits':len(sets),'external_axioms':len(used),'dependencies':len(closure),'lane_bytes':d['lane_bytes'],'attempts':len(entries)},indent=2))
