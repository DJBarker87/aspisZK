#!/usr/bin/env python3
"""Read-only exact-source receipt and reuse collector. Never launches gates."""
import hashlib,json,pathlib,re,subprocess
R=pathlib.Path(__file__).resolve().parent
ROOT=R.parents[3]
W='/home/dombarker/project-offloads/future-version-20261111'
LANE=W+'/p0/vcons'
def g(*args):
 return subprocess.check_output(['git',*args],text=True).strip()
def sha(data): return hashlib.sha256(data).hexdigest()
previous=json.loads((R/'VAULT-CONS-ROUND16-REUSE.json').read_text())['host_fingerprints']
lean=[R.parent/'lean/refine/AspisVaultSequenceSolvency17.lean']
paths=list(previous)
for p in lean:
 rel=p.relative_to(R.parent/'lean/refine').as_posix()
 paths.extend([LANE+'/'+rel,LANE+'/objs-x21/'+p.stem+'.olean'])
script='''import pathlib,json,hashlib,subprocess
W=%r
lane=pathlib.Path(W+'/p0/vcons')
paths=%r
out={'fingerprints':{},'receipts':{},'resolutions':{}}
for p in paths:
 q=pathlib.Path(p)
 out['fingerprints'][p]=hashlib.sha256(q.read_bytes()).hexdigest() if q.exists() else None
 out['resolutions'][p]=str(q.resolve())
for q in sorted(pathlib.Path(W+'/receipts').glob('VAULT-CONS-r17-*')):
 out['receipts'][q.name]={f.name:f.read_text() for f in q.iterdir() if f.is_file()}
out['compile_scripts']={name:(lane/name).read_text() for name in ['compile-r10.sh','compile-r16.sh']}
out['overlay']=json.loads((lane/'round17-overlay.json').read_text())
out['lane_bytes']=int(subprocess.check_output(['du','-sb',str(lane)]).split()[0])
out['env_sha256']=hashlib.sha256(pathlib.Path(W+'/x21env/env/lean_path_joint.txt').read_bytes()).hexdigest()
print(json.dumps(out))
'''%(W,paths)
data=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=script.encode()))
log=[(int(t),h) for t,h in (l.split() for l in g('log','--format=%ct %H').splitlines())]
compiles=[]
for attempt,receipt in data['receipts'].items():
 stdout=receipt.get('stdout.log','')
 m=re.search(r'(?m)^([0-9a-f]{64})  (.+\.lean)$',stdout)
 assert m,(attempt,'missing source hash')
 source_hash,host_target=m.groups()
 relative=host_target.split('/p0/vcons/',1)[1]
 target='docs/research/future-version/lean/refine/'+relative
 start=float(receipt['scope_wall'].split()[0])
 candidates=[h for t,h in log if t<=start]
 revision=next((h for h in candidates if sha(subprocess.run(['git','show',h+':'+target],capture_output=True).stdout)==source_hash),None)
 assert revision,(attempt,'no committed source snapshot')
 command=receipt['argv.txt'].strip().splitlines()
 elapsed=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.+)',receipt['time.log'])
 rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',receipt['time.log'])
 swaps=re.search(r'Swaps: (\d+)',receipt['time.log'])
 compiles.append({'attempt':attempt,'source_revision':revision,'target':target,'host_target':host_target,
  'source_sha256':source_hash,'LEAN_PATH':stdout.splitlines()[0],
  'launch_command':f'test ! -e {W}/p0/HOLD && FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 '+' '.join(command),
  'exit':int(receipt['exit']),'wall':elapsed[1],'peak_rss_kib':int(rss[1]),'swaps':int(swaps[1]),
  'receipt_root':W+'/receipts/'+attempt,'receipt':receipt})
final=[]
for p in lean:
 h=sha(p.read_bytes());matches=[x for x in compiles if x['source_sha256']==h and x['exit']==0]
 assert matches,(p,'no clean exact-source receipt')
 chosen=max(matches,key=lambda x:float(x['receipt']['scope_wall'].split()[0]))
 assert 'sorryAx' not in chosen['receipt']['stdout.log'],p
 final.append({'target':p.relative_to(ROOT).as_posix(),'sha256':h,'successful_attempt':chosen['attempt'],
   'object_sha256':data['fingerprints'][LANE+'/objs-x21/'+p.stem+'.olean'],
   'resolved_object':data['resolutions'][LANE+'/objs-x21/'+p.stem+'.olean']})
(R/'VAULT-CONS-ROUND17-COMPILES.json').write_text(json.dumps({'merge_baseline':'82cb2f1c28d482eb1cd3840f9b8491cdc1ea75b8','compile_scripts':data['compile_scripts'],'compiles':compiles,'final':final},indent=2)+'\n')
fps={p:{'actual':h,'resolved':data['resolutions'][p],**({'previous':previous[p]['actual'],'match_previous':h==previous[p]['actual']} if p in previous else {})} for p,h in data['fingerprints'].items()}
changes={p:x for p,x in fps.items() if x.get('match_previous') is False}
print('Changed prior fingerprint paths:',json.dumps(changes,indent=2))
(R/'VAULT-CONS-ROUND17-REUSE-CHANGES.json').write_text(json.dumps(changes,indent=2)+'\n')
assert not changes
assert all(x['actual'] for x in fps.values())
(R/'VAULT-CONS-ROUND17-REUSE.json').write_text(json.dumps({'reused_record':'VAULT-CONS-ROUND16-REUSE.json','reused_compile_records':['VAULT-CONS-ROUND16-COMPILES.json','VAULT-CONFIG-ROUND13-COMPILES.json'],'host_fingerprints':fps,'fresh_overlay':data['overlay'],'lane_bytes':data['lane_bytes'],'env_sha256':data['env_sha256'],'unchanged_gate_reruns':0},indent=2)+'\n')
audits=[]
selected={x['successful_attempt'] for x in final}
for c in compiles:
 if c['attempt'] not in selected: continue
 for name,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",c['receipt']['stdout.log']):
  audits.append({'theorem_or_definition':name,'attempt':c['attempt'],'axioms':[x.strip() for x in axs.split(',') if x.strip()]})
old=json.loads((R/'VAULT-CONS-ROUND16-AXIOMS.json').read_text())
def normal(x):return x.removeprefix('AspisX2.')
byname={normal(x['axiom']):x for x in old['external_axioms']}
externals={x for a in audits for x in a['axioms']}-{'propext','Classical.choice','Quot.sound'}
missing=sorted(x for x in externals if normal(x) not in byname)
assert not missing,missing
mapping=[dict(byname[n],printed_labels=sorted(x for x in externals if normal(x)==n)) for n in sorted({normal(x) for x in externals})]
(R/'VAULT-CONS-ROUND17-AXIOMS.json').write_text(json.dumps({'audits':audits,'mapping_sources':['VAULT-CONS-ROUND16-AXIOMS.json'],'external_axioms':mapping,'unmapped_or_forbidden':missing},indent=2)+'\n')
statements=['# Round 17 — complete numbered source statements and final audits','',
 'These are conditional source/runtime accounting theorems. Status: target not yet established.','']
for p in lean:
 statements.extend(['## '+p.name,'','```lean']+[f'{i:4} {l}'.rstrip() for i,l in enumerate(p.read_text().splitlines(),1)]+['```',''])
for c in compiles:
 if c['attempt'] in selected:
  statements+=['## '+c['attempt'],'','```text',c['receipt']['stdout.log'],'```','']
# Reproduce the exact inherited packages for statement auditing, without recompiling.
for name in ['AspisVaultConservationStatement4.lean','AspisVaultTransactionSequence13.lean',
 'AspisVaultCommittedRoots13.lean','AspisVaultRootSequence13.lean',
 'AspisVaultCustodyBytes11.lean',
 'AspisVaultTransactionAccounting16.lean','AspisVaultNonPoolAccounting16.lean',
 'AspisVaultPoolAccounting16.lean','AspisVaultRootAccounting16.lean',
 'AspisVaultPoolArithmetic16.lean']:
 p=R.parent/'lean/refine'/name
 if p.exists():
  statements+=['## Inherited package source: '+name,'','```lean']+[f'{i:4} {l}'.rstrip() for i,l in enumerate(p.read_text().splitlines(),1)]+['```','']
(R/'VAULT-CONS-ROUND17-STATEMENTS.md').write_text('\n'.join(statements)+'\n')
print('final modules',len(final),'attempts',len(compiles),'audits',len(audits),'mapped externals',len(mapping),'reused matching artifacts',len(previous),'lane bytes',data['lane_bytes'])
for f in final:
 c=next(c for c in compiles if c['attempt']==f['successful_attempt'])
 print(c['attempt'],c['exit'],c['wall'],c['peak_rss_kib'],c['swaps'])
