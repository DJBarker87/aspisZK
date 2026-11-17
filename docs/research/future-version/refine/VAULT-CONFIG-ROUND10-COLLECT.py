"""Collect focused X21 receipts without recompiling unchanged modules."""
from pathlib import Path
import hashlib,json,re,subprocess
B=Path('docs/research/future-version'); O=B/'refine'
W='/home/dombarker/project-offloads/future-version-20261111'
H='dombarker@100.108.41.90'
P=B/'lean/refine/AspisVaultFreezeGap10.lean'
def sha(b):return hashlib.sha256(b).hexdigest()
def git(*a):return subprocess.check_output(['git',*a])
revs=['a19bb80b934','14cef16d058','453be106d3f','a27e1ab4697']
old=json.loads((O/'VAULT-CONFIG-ROUND9-REUSE.json').read_text())
request={'w':W,'deps':old['dependencies'],'attempts':[f'VAULT-CONFIG-r10-freeze-{i:02}' for i in range(1,5)]}
code='''
from pathlib import Path
import hashlib,json
r=json.loads(REQUEST);w=Path(r['w'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
roots=[w/'state-rekey/objs-x21',w/'p0/rekey/objs-x21',w/'p0/vault/objs-x21']+[Path(p) for p in (w/'x21env/env/lean_path_joint.txt').read_text().strip().split(':')]
# Only the unchanged direct dependency is needed; reuse its transitive accepted record.
dep=r['deps']['AspisVaultPrimitive3'];obj=next(p/'AspisVaultPrimitive3.olean' for p in roots if (p/'AspisVaultPrimitive3.olean').exists())
receipts={a:{p.name:p.read_text() for p in (w/'receipts'/a).iterdir() if p.is_file()} for a in r['attempts']}
sealed={str(p.relative_to(w/'x21env/joint/out')):sha(p) for p in (w/'x21env/joint/out').rglob('*') if p.is_file()}
print(json.dumps({'receipts':receipts,'direct_dependency':dict(dep,resolved_object=str(obj),current_object_sha256=sha(obj)),
 'LEAN_PATH':':'.join(map(str,roots)),'sealed_program_objects':sealed,
 'raw_sources':{str(p):sha(p) for p in [w/'pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2/Funs.lean',w/'pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2/Types.lean']},
 'lane_bytes':sum(p.stat().st_size for p in (w/'p0/vault').rglob('*') if p.is_file())}))
'''.replace('REQUEST',repr(json.dumps(request)))
r=subprocess.run(['ssh','-o','BatchMode=yes',H,'python3','-'],input=code,text=True,capture_output=True,check=True)
d=json.loads(r.stdout)
assert d['direct_dependency']['current_object_sha256']==d['direct_dependency']['object_sha256']
assert d['direct_dependency']['sha256']==sha((B/'lean/refine/AspisVaultPrimitive3.lean').read_bytes())
g=json.loads((O/'REKEY-X21-20261117-round6/FINAL-GUARD.json').read_text())
assert all(d['sealed_program_objects'][k]==v for k,v in g['sealed_program_objects_verified'].items())
a=[]
for i,rev in enumerate(revs,1):
 attempt=f'VAULT-CONFIG-r10-freeze-{i:02}';receipt=d['receipts'][attempt]
 src=git('show',f'{rev}:{P}')
 assert sha(src) in receipt['stdout.log']
 assert receipt['stdout.log'].splitlines()[0]==d['LEAN_PATH']
 a.append({'module':P.stem,'source':str(P),'source_revision':git('rev-parse',rev).decode().strip(),
 'source_sha256':sha(src),'attempt':attempt,'exit':int(receipt['exit']),
 'LEAN_PATH':d['LEAN_PATH'],'receipt_root':W+'/receipts/'+attempt,
 'launch_command':f'test ! -e {W}/p0/HOLD && FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 300 bash {W}/p0/vault/round10-run.sh',
 'lean_command':f'lean -j1 -M7000 -DElab.async=false -R {W}/p0/vault -o {W}/p0/vault/objs-x21/{P.stem}.olean {W}/p0/vault/{P.name}',
 'receipt':receipt})
assert a[-1]['exit']==0 and a[-1]['source_sha256']==sha(P.read_bytes())
(O/'VAULT-CONFIG-ROUND10-COMPILES.json').write_text(json.dumps(a,indent=2)+'\n')
sets={n:re.split(r',\s*',s.strip()) for n,s in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",a[-1]['receipt']['stdout.log'])}
assert len(sets)==3
assert all(set(v)<={'propext','Classical.choice','Quot.sound','solana_pubkey.Pubkey'} for v in sets.values())
lookup=json.loads((O/'VAULT-CONFIG-ROUND9-AXIOMS.json').read_text())
pub=next(x for x in lookup['external_axioms'] if x['axiom']=='solana_pubkey.Pubkey')
(O/'VAULT-CONFIG-ROUND10-AXIOMS.json').write_text(json.dumps({'theorems':sets,'external_axioms':[pub],'unmapped_or_forbidden':[]},indent=2)+'\n')
reuse={k:v for k,v in d.items() if k!='receipts'}
reuse['transitive_reuse']='VAULT-CONFIG-ROUND9-REUSE.json; unchanged AspisVaultPrimitive3 dependency closure; no replay'
reuse['guard']='REKEY-X21-20261117-round6/FINAL-GUARD.json: all sealed program object fingerprints match'
(O/'VAULT-CONFIG-ROUND10-REUSE.json').write_text(json.dumps(reuse,indent=2)+'\n')
(O/'VAULT-CONFIG-ROUND10-STATEMENTS.md').write_text('# Round 10 complete statements and final audit\n\n```lean\n'+ '\n'.join(f'{i:4} {l}' for i,l in enumerate(P.read_text().splitlines(),1))+'\n```\n\n```text\n'+a[-1]['receipt']['stdout.log']+'\n```\n')
print(json.dumps({'exit':a[-1]['exit'],'source_sha256':sha(P.read_bytes()),'axioms':sets,'lane_bytes':d['lane_bytes']},indent=2))
