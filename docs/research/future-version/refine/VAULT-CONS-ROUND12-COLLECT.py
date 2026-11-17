#!/usr/bin/env python3
"""Collect round-12 STOP receipts; fingerprint reuse; never launch builds."""
import hashlib,json,pathlib,re,subprocess
R=pathlib.Path(__file__).resolve().parent
W='/home/dombarker/project-offloads/future-version-20261111'
prior=json.loads((R/'VAULT-CONS-ROUND11-REUSE.json').read_text())['host_fingerprints']
attempts=[('stop-01','61f95fe34df'),('stop-02','c6f45ac2559'),('stop-03','d471b4e3344'),('stop-04','0ea730874a2'),('stop-05','b97b39695e8')]
name='AspisVaultOperationalBridgeStop12'
new=[W+'/p0/vcons/'+name+'.lean',W+'/p0/vcons/objs-x21/'+name+'.olean']
script='''import pathlib,hashlib,json
W=%r
out={'fingerprints':{},'receipts':{}}
for p in %r:
 q=pathlib.Path(p);out['fingerprints'][p]=hashlib.sha256(q.read_bytes()).hexdigest() if q.exists() else None
for a in %r:
 q=pathlib.Path(W+'/receipts/VAULT-CONS-r12-'+a)
 out['receipts'][a]={f.name:f.read_text() for f in q.iterdir() if f.is_file()}
out['compile_script']=pathlib.Path(W+'/p0/vcons/compile-r10.sh').read_text()
out['hold_present']=pathlib.Path(W+'/p0/HOLD').exists()
out['lane_bytes']=sum(q.stat().st_size for q in pathlib.Path(W+'/p0/vcons').rglob('*') if q.is_file())
print(json.dumps(out))
'''%(W,list(prior)+new,[a for a,_ in attempts])
d=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=script.encode()))
compiles=[]
for a,rev in attempts:
 receipt=d['receipts'][a];stdout=receipt.get('stdout.log','');m=re.search(r'(?m)^([0-9a-f]{64})  (.+\.lean)$',stdout)
 compiles.append({'attempt':'VAULT-CONS-r12-'+a,'source_revision':subprocess.check_output(['git','rev-parse',rev],text=True).strip(),'source_sha256':m[1], 'target':m[2],'LEAN_PATH':stdout.splitlines()[0],'launch_command':f'test ! -e {W}/p0/HOLD && FV_CAP_G=8 bash {W}/fv_slot.sh VAULT-CONS-r12-{a} 180 bash {W}/p0/vcons/compile-r10.sh {name}','receipt_root':W+'/receipts/VAULT-CONS-r12-'+a,'receipt':receipt})
(R/'VAULT-CONS-ROUND12-COMPILES.json').write_text(json.dumps({'compile_script':d['compile_script'],'compiles':compiles},indent=2)+'\n')
fps={p:{'actual':h,**({'expected_previous':prior[p]['actual'],'match_previous':h==prior[p]['actual']} if p in prior else {})} for p,h in d['fingerprints'].items()}
(R/'VAULT-CONS-ROUND12-REUSE.json').write_text(json.dumps({'reused_records':['VAULT-CONS-ROUND11-REUSE.json','VAULT-CONS-ROUND11-COMPILES.json','VAULT-CONFIG-ROUND13-COMPILES.json'],'host_fingerprints':fps,'unchanged_gate_reruns':0,'lane_bytes':d['lane_bytes']},indent=2)+'\n')
audits=[{'theorem':n,'axioms':[x.strip() for x in a.split(',') if x.strip()]} for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",d['receipts']['stop-05']['stdout.log'])]
external={x for a in audits for x in a['axioms']}-{'propext','Classical.choice','Quot.sound'}
old=json.loads((R/'VAULT-CONFIG-ROUND13-AXIOMS.json').read_text())['external_axioms']
mapping=[x for x in old if x['axiom'] in external];unmapped=external-{x['axiom'] for x in mapping}
(R/'VAULT-CONS-ROUND12-AXIOMS.json').write_text(json.dumps({'audits':audits,'mapping_source':'VAULT-CONFIG-ROUND13-AXIOMS.json','external_axioms':mapping,'unmapped_or_forbidden':sorted(unmapped)},indent=2)+'\n')
source=R.parent/('lean/refine/'+name+'.lean')
numbered='\n'.join(f'{i:4}: {l}' for i,l in enumerate(source.read_text().splitlines(),1))
(R/'VAULT-CONS-ROUND12-STATEMENTS.md').write_text('# Round 12 STOP: complete source and printed statements\n\nStatus: target not yet established. Interface counterexample, not deployed execution.\n\n```lean\n'+numbered+'\n```\n\n## Final compiler stdout\n\n```text\n'+d['receipts']['stop-05']['stdout.log']+'\n```\n')
print('audits',len(audits),'external labels',len(external),'unmapped',sorted(unmapped),'reused fingerprints',len(prior),'lane_bytes',d['lane_bytes'])
assert len(audits)==6
assert not unmapped
assert all(v['match_previous'] for v in fps.values() if 'match_previous' in v)
assert hashlib.sha256(source.read_bytes()).hexdigest()==compiles[-1]['source_sha256']
assert d['receipts']['stop-05']['exit'].strip()=='0'
assert not any('sorryAx' in a['axioms'] for a in audits)
