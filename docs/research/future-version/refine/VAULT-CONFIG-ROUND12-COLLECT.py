"""Collect focused X21 receipts and hash-check reuse; never compile/replay."""
from pathlib import Path
import hashlib,json,re,subprocess
B=Path('docs/research/future-version'); S=B/'lean/refine'; O=B/'refine'
W='/home/dombarker/project-offloads/future-version-20261111'; H='dombarker@100.108.41.90'
def sha(b): return hashlib.sha256(b).hexdigest()
def git(*a): return subprocess.check_output(['git',*a]).decode().strip()
mods=['AspisVaultPoolEffects12','AspisVaultPoolSource12','AspisVaultPoolFold12','AspisVaultPoolHandlers12',
 'contracts/RuntimeFaithfulPool6','contracts/SPL_LEGACY_EXEC21_poolAmount12',
 'contracts/RUNTIME_CUSTODY21_poolForeign12','contracts/AccountWriteBoundary_poolFrame12']
steps=[('effects-'+str(i).zfill(2),mods[0]) for i in range(1,5)]
steps += [('source-'+str(i).zfill(2),mods[1]) for i in range(1,8)]
steps += [('fold-01',mods[2]),('fold-02',mods[2]),('handlers-01',mods[3]),('handlers-02',mods[3]),('handlers-03',mods[3]),
 ('runtime-facade-01',mods[4]),('spl-facade-01',mods[5]),('foreign-facade-01',mods[6]),('write-facade-01',mods[7])]
# Local refinement import closure; imported library objects remain sealed X21.
closure={}
def walk(mod):
 p=S/(mod.replace('.','/')+'.lean')
 if not p.exists() or mod in closure:return
 closure[mod]={'source':str(p),'source_sha256':sha(p.read_bytes())}
 for dep in re.findall(r'^import\s+(\S+)',p.read_text(),re.M):walk(dep)
for m in mods:walk(m.replace('/','.'))
old=json.loads((O/'VAULT-CONFIG-ROUND9-REUSE.json').read_text())
request={'w':W,'attempts':['VAULT-CONFIG-r12-'+x for x,_ in steps],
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
assert d['raw_sources']==json.loads((O/'VAULT-CONFIG-ROUND11-REUSE.json').read_text())['raw_sources']
guard=json.loads((O/'REKEY-X21-20261117-round6/FINAL-GUARD.json').read_text())
assert all(d['sealed_program_objects'][k]==v for k,v in guard['sealed_program_objects_verified'].items())
for m,v in closure.items():
 v.update(d['dependencies'][m]); assert v['object_sha256'],m
 if 'host_source_sha256' in v:assert v['host_source_sha256']==v['source_sha256'],m
 if m in old['dependencies']:
  prior=old['dependencies'][m]
  assert v['source_sha256']==prior['sha256'] and v['object_sha256']==prior['object_sha256'],m
  v['reused_evidence']='VAULT-CONFIG-ROUND9-REUSE.json (accepted X21 transitive receipts)'
 else:
  v['reused_evidence']='Round 11 exact-source receipts, or Round 12 new focused receipts'
# Preserve every failed attempt; only exact final hashes with clean audits count.
entries=[]
for step,mod in steps:
 attempt='VAULT-CONFIG-r12-'+step;rec=d['receipts'][attempt];p=S/(mod+'.lean')
 h=re.search(r'^([0-9a-f]{64})  ',rec['stdout.log'],re.M).group(1)
 rev=None
 for candidate in git('log','--format=%H','--',str(p)).splitlines():
  content=subprocess.check_output(['git','show',candidate+':'+str(p)])
  if sha(content)==h:rev=candidate;break
 entry={'attempt':attempt,'module':mod.replace('/','.'),'source':str(p),
  'source_sha256':h,'source_revision':rev or 'uncommitted preflight based on dd14a5a3cfa; never accepted as final',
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
for prior_round in [8,9,11]:
 lookup=json.loads((O/f'VAULT-CONFIG-ROUND{prior_round}-AXIOMS.json').read_text())
 externals.update({x['axiom']:x for x in lookup['external_axioms']})
for canonical,row in list(externals.items()):
 if canonical.startswith('AspisX2.'):
  alias=canonical[len('AspisX2.'):]
  externals.setdefault(alias,dict(row,axiom=alias,canonical_axiom=canonical))
used=set().union(*(set(v) for v in sets.values()))-{'propext','Classical.choice','Quot.sound'}
assert used<=set(externals),used-set(externals)
(O/'VAULT-CONFIG-ROUND12-COMPILES.json').write_text(json.dumps(entries,indent=2)+'\n')
(O/'VAULT-CONFIG-ROUND12-AXIOMS.json').write_text(json.dumps({'audits':sets,'external_axioms':[externals[x] for x in sorted(used)],'unmapped_or_forbidden':[]},indent=2)+'\n')
d.pop('receipts');d['dependencies']=closure
d['guard']='All sealed program objects match REKEY-X21-20261117-round6/FINAL-GUARD.json'
d['reuse']='No full regression. Accepted round 8/9/11 source/object/receipt chain reused; all located local source and resolved object hashes freshly checked.'
(O/'VAULT-CONFIG-ROUND12-REUSE.json').write_text(json.dumps(d,indent=2)+'\n')
s='# Round 12 full sources, statements, hypotheses and final axiom audits\n'
for x in final:
 p=Path(x['source']);s+='\n## '+str(p)+'\n\n```lean\n'+'\n'.join(f'{i:4} {l}' for i,l in enumerate(p.read_text().splitlines(),1))+'\n```\n\n```text\n'+x['receipt']['stdout.log']+'\n```\n'
(O/'VAULT-CONFIG-ROUND12-STATEMENTS.md').write_text(s)
sources=json.loads((O/'VAULT-CONFIG-ROUND11-SOURCES.json').read_text())
for name,path in [('processor','/tmp/vault11-processor.rs'),('state','/tmp/vault11-state.rs')]:
 assert sha(Path(path).read_bytes())==sources[name]['sha256']
sources['round12_semantics']={'InitializeAccount3':'processor.rs:84-138: existing initialized account returns AlreadyInUse at 104-106 before packing.',
 'TransferChecked':'processor.rs:227-340: frozen rejection 249; delegate mutation 269-294 excluded by clean source; self-transfer early return 308; checked amount writes 308-319; native lamports branch 321-331 excluded by non-native; pack 334-339.',
 'packing':'state.rs:151-183: Account fields and unchanged optional payload handling; only amount is changed for the selected clean non-native vault.',
 'runtime':'RUNTIME-CUSTODY21 foreign-owner/data exclusion; AccountWriteBoundary form 2 write other-key frame. Per-CPI failed effect rollback is full SPL/runtime semantics, separate from pending whole-transaction RuntimeAtomic6.',
 'status':'Reference semantics, not a deployed image observation; decoder, refreshed physical-copy and complete occurrence linkage remain required.'}
(O/'VAULT-CONFIG-ROUND12-SOURCES.json').write_text(json.dumps(sources,indent=2)+'\n')
print(json.dumps({'finals':len(final),'audits':len(sets),'external_axioms':len(used),'dependencies':len(closure),'lane_bytes':d['lane_bytes'],'attempts':len(entries)},indent=2))
