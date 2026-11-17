"""Collect exact serial focused X21 receipts; do not replay unchanged proofs."""
from pathlib import Path
import hashlib,json,re,subprocess
B=Path('docs/research/future-version');O=B/'refine';S=B/'lean/refine'
W='/home/dombarker/project-offloads/future-version-20261111';H='dombarker@100.108.41.90'
def sha(b):return hashlib.sha256(b).hexdigest()
def git(*a):return subprocess.check_output(['git',*a])
metas=[
 ('split-01','3af5f96214f','AspisVaultCustodySplit11'),
 ('bytes-01','23ecaeb352f','AspisVaultCustodyBytes11'),
 ('spl-01','23ecaeb352f','contracts/SPL_LEGACY_EXEC21_custodySplit11'),
 ('runtime-01','23ecaeb352f','contracts/RUNTIME_CUSTODY21_custodySplit11'),
 ('split-02','6b1265ee09f','AspisVaultCustodySplit11'),
 ('projections-01','bcd60f1c5f3','AspisVaultCustodyProjections11'),
 ('bytes-02','4b43d723787','AspisVaultCustodyBytes11'),
 ('projections-02','4b43d723787','AspisVaultCustodyProjections11'),
 ('split-03','4b43d723787','AspisVaultCustodySplit11'),
 ('spl-facade-01','4b43d723787','contracts/SPL_LEGACY_EXEC21_custodySplit11'),
 ('runtime-facade-01','4b43d723787','contracts/RUNTIME_CUSTODY21_custodySplit11'),
 ('gate-01','370eb4d0576','AspisVaultNestedGate11'),
 ('origin-01','e96347de756','AspisVaultOriginProjection11'),
 ('nonpool-01','e96347de756','AspisVaultNonPool11'),
 ('freeze-authority-01','7de55fec71b','AspisVaultFreezeAuthority11'),
 ('origin-facade-01','7de55fec71b','contracts/RUNTIME_CUSTODY21_nonPoolOrigins11'),
 ('stack-facade-01','7de55fec71b','contracts/RuntimeStackHeight_nested11'),
 ('freeze-facade-01','7de55fec71b','contracts/SPL_LEGACY_EXEC21_freezeAuthorityNone11')]
req={'w':W,'attempts':['VAULT-CONFIG-r11-'+x[0] for x in metas]}
remote='''
from pathlib import Path
import hashlib,json
r=json.loads(REQUEST);w=Path(r['w'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
roots=[w/'state-rekey/objs-x21',w/'p0/rekey/objs-x21',w/'p0/vault/objs-x21']+[Path(p) for p in (w/'x21env/env/lean_path_joint.txt').read_text().strip().split(':')]
receipts={a:{p.name:p.read_text() for p in (w/'receipts'/a).iterdir() if p.is_file()} for a in r['attempts']}
deps={}
for mod in ['AspisVaultFreezeGap10','AspisVaultConfiguration','AspisStateDispatcherLogs5']:
 obj=next(p/(mod+'.olean') for p in roots if (p/(mod+'.olean')).exists())
 deps[mod]={'resolved_object':str(obj),'object_sha256':sha(obj)}
raw=[w/'pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2'/n for n in ['Funs.lean','Types.lean']]
raw += [w/'x7/runs/cand-ad4956469732/verifier/aeneas/raw/AspisX1'/n for n in ['Funs.lean','Types.lean']]
print(json.dumps({'LEAN_PATH':':'.join(map(str,roots)),'receipts':receipts,'dependencies':deps,
 'raw_sources':{str(p):sha(p) for p in raw},
 'sealed_program_objects':{str(p.relative_to(w/'x21env/joint/out')):sha(p) for p in (w/'x21env/joint/out').rglob('*') if p.is_file()},
 'lane_bytes':sum(p.stat().st_size for p in (w/'p0/vault').rglob('*') if p.is_file())}))
'''.replace('REQUEST',repr(json.dumps(req)))
r=subprocess.run(['ssh','-o','BatchMode=yes',H,'python3','-'],input=remote,text=True,capture_output=True,check=True)
d=json.loads(r.stdout)
g=json.loads((O/'REKEY-X21-20261117-round6/FINAL-GUARD.json').read_text())
assert all(d['sealed_program_objects'][k]==v for k,v in g['sealed_program_objects_verified'].items())
old=json.loads((O/'VAULT-CONFIG-ROUND9-REUSE.json').read_text())
for mod,v in d['dependencies'].items():
 p=S/(mod+'.lean');v['source']=str(p);v['source_sha256']=sha(p.read_bytes())
 if mod=='AspisVaultFreezeGap10':
  receipt=json.loads((O/'VAULT-CONFIG-ROUND10-COMPILES.json').read_text())[-1]
  assert v['source_sha256']==receipt['source_sha256']
  v['accepted_receipt']=receipt['receipt_root']
 else:
  olddep=old['dependencies'][mod]
  assert v['source_sha256']==olddep['sha256'] and v['object_sha256']==olddep['object_sha256']
  v['transitive_reuse_record']='VAULT-CONFIG-ROUND9-REUSE.json'
a=[]
for step,rev,mod in metas:
 attempt='VAULT-CONFIG-r11-'+step;rec=d['receipts'][attempt];p=S/(mod+'.lean')
 src=git('show',f'{rev}:{p}');h=sha(src)
 assert h in rec['stdout.log']
 assert rec['stdout.log'].splitlines()[0]==d['LEAN_PATH']
 script='round11-run.sh' if step=='split-01' else 'round11-module.sh '+mod
 a.append({'module':mod.replace('/','.'),'source':str(p),'source_revision':git('rev-parse',rev).decode().strip(),
 'source_sha256':h,'attempt':attempt,'exit':int(rec['exit']),
 'LEAN_PATH':d['LEAN_PATH'],'receipt_root':W+'/receipts/'+attempt,
 'launch_command':f'test ! -e {W}/p0/HOLD && FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 300 bash {W}/p0/vault/{script}',
 'lean_command':f'lean -j1 -M7000 -DElab.async=false -R {W}/p0/vault -o {W}/p0/vault/objs-x21/{mod}.olean {W}/p0/vault/{mod}.lean',
 'receipt':rec})
finals=[a[i] for i in [6,7,8,9,10,11,12,13,14,15,16,17]]
assert all(x['exit']==0 and x['source_sha256']==sha(Path(x['source']).read_bytes()) for x in finals)
sets={n:re.split(r',\s*',s.strip()) for x in finals for n,s in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",x['receipt']['stdout.log'])}
assert len(sets)==17,len(sets)
lookup=json.loads((O/'VAULT-CONFIG-ROUND9-AXIOMS.json').read_text())
externals={x['axiom']:x for x in lookup['external_axioms']}
used=set().union(*(set(v) for v in sets.values()))-{'propext','Classical.choice','Quot.sound'}
assert used <= set(externals),used-set(externals)
(O/'VAULT-CONFIG-ROUND11-COMPILES.json').write_text(json.dumps(a,indent=2)+'\n')
(O/'VAULT-CONFIG-ROUND11-AXIOMS.json').write_text(json.dumps({'theorems':sets,'external_axioms':[externals[n] for n in sorted(used)],'unmapped_or_forbidden':[]},indent=2)+'\n')
d.pop('receipts');d['guard']='All sealed program objects match REKEY-X21-20261117-round6/FINAL-GUARD.json'
d['reuse']='Round 10 counterexample object and round 9 accepted transitive source/object closure; no unchanged full replay'
(O/'VAULT-CONFIG-ROUND11-REUSE.json').write_text(json.dumps(d,indent=2)+'\n')
statements='# Round 11 complete statements, definitions and axiom audits\n'
for x in finals:
 p=Path(x['source']);statements+='\n## '+str(p)+'\n\n```lean\n'+'\n'.join(f'{i:4} {l}' for i,l in enumerate(p.read_text().splitlines(),1))+'\n```\n\n```text\n'+x['receipt']['stdout.log']+'\n```\n'
(O/'VAULT-CONFIG-ROUND11-STATEMENTS.md').write_text(statements)
sources=json.loads((O/'VAULT-CONFIG-ROUND10-SOURCES.json').read_text())
sources['round11_notes']={'processor':'FreezeAccount/ThawAccount 713-753; validate_owner 989-1023 includes multisig threshold without authority-account signer; reference only, no deployment observation.',
 'root_scope':'RUNTIME-CUSTODY21 permits attempted nested Pool invocations. The pinned source rejects before dispatch: processor.rs:1098,1243-1264; nested_no_calls11 plus faithful signer-origin/trace and RuntimeStackHeight projections excludes signer origination.'}
for name,path in [('processor','/tmp/vault11-processor.rs'),('state','/tmp/vault11-state.rs')]:
 assert sources[name]['sha256']==sha(Path(path).read_bytes())
sources['read_date']='2026-11-17'
sources['round11_notes']['mint_none']='Existing initialized mint: process_set_authority FreezeAccount at processor.rs:493-508 cannot re-enable None; history persistence proved in mint_none_persists11.'
sources['pool_cpi_gate']={'pin':'25693841f3e','source':'programs/aspis-pool/src/processor.rs','sha256':sha(git('show','25693841f3e:programs/aspis-pool/src/processor.rs')),'lines':'1098 and 1243-1264','trust_rows':['RuntimeStackHeight (Pool trust map row 66)','SdkConstant (Pool trust map row 30)']}
(O/'VAULT-CONFIG-ROUND11-SOURCES.json').write_text(json.dumps(sources,indent=2)+'\n')
print(json.dumps({'finals':[(x['module'],x['exit']) for x in finals],'axiom_audits':len(sets),'external_axioms':len(used),'lane_bytes':d['lane_bytes']},indent=2))
