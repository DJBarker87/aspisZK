#!/usr/bin/env python3
"""Read-only receipt/fingerprint collector; never launches a build."""
import hashlib,json,pathlib,re,subprocess
R=pathlib.Path(__file__).resolve().parent
W='/home/dombarker/project-offloads/future-version-20261111'
previous=json.loads((R/'VAULT-CONS-ROUND7-REUSE.json').read_text())['host_fingerprints']
attempts=[('runtime-01','598a1c2d7c3'),('spl-01','598a1c2d7c3'),('runtime-flat-01','68313881f40'),('spl-flat-01','68313881f40'),('prefix-01','68313881f40'),('prefix-02','e09b3bba908'),('prefix-03','e0c71d2578f'),('prefix-04','f2782d20a0e'),('prefix-05','a1a0cc36dd6')]
paths=list(previous)
for f in ['contracts/RuntimeOwnerChange8.lean','contracts/SPL_LEGACY_EXEC21_ownerChange8.lean','AspisVaultClosePrefix10.lean','objs-x21/RuntimeOwnerChange8.olean','objs-x21/SPL_LEGACY_EXEC21_ownerChange8.olean','objs-x21/AspisVaultClosePrefix10.olean']:
 paths.append(W+'/p0/vcons/'+f)
script='''import pathlib,json,hashlib
W=%r
paths=%r
attempts=%r
out={'fingerprints':{},'receipts':{}}
for p in paths:
 q=pathlib.Path(p)
 out['fingerprints'][p]=hashlib.sha256(q.read_bytes()).hexdigest() if q.exists() else None
for a in attempts:
 q=pathlib.Path(W+'/receipts/VAULT-CONS-r10-'+a)
 out['receipts'][a]={f.name:f.read_text() for f in q.iterdir() if f.is_file()}
out['compile_script']=pathlib.Path(W+'/p0/vcons/compile-r10.sh').read_text()
out['hold_present']=pathlib.Path(W+'/p0/HOLD').exists()
print(json.dumps(out))
'''%(W,paths,[a for a,_ in attempts])
data=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=script.encode()))
compiles=[]
for a,rev in attempts:
 receipt=data['receipts'][a];stdout=receipt.get('stdout.log','')
 m=re.search(r'(?m)^([0-9a-f]{64})  (.+\.lean)$',stdout)
 compiles.append({'attempt':'VAULT-CONS-r10-'+a,'source_revision':subprocess.check_output(['git','rev-parse',rev],text=True).strip(),'source_sha256':m[1] if m else None,'target':m[2] if m else None,'LEAN_PATH':stdout.splitlines()[0] if stdout else '', 'launch_command':f'test ! -e {W}/p0/HOLD && FV_CAP_G=8 bash {W}/fv_slot.sh VAULT-CONS-r10-{a} 180 bash {W}/p0/vcons/compile-'+('r3' if a in ['runtime-01','spl-01'] else 'r10')+'.sh '+('contracts/RuntimeOwnerChange8' if a.startswith('runtime') else 'contracts/SPL_LEGACY_EXEC21_ownerChange8' if a.startswith('spl') else 'AspisVaultClosePrefix10'),'receipt_root':W+'/receipts/VAULT-CONS-r10-'+a,'receipt':receipt})
(R/'VAULT-CONS-ROUND10-COMPILES.json').write_text(json.dumps({'base_revision':'4dd7674a9de','compile_script':data['compile_script'],'compiles':compiles},indent=2)+'\n')
fps={p:{'actual':h,**({'expected_previous':previous[p]['actual'],'match_previous':h==previous[p]['actual']} if p in previous else {})} for p,h in data['fingerprints'].items()}
(R/'VAULT-CONS-ROUND10-REUSE.json').write_text(json.dumps({'reused_records':['VAULT-CONS-ROUND7-REUSE.json','VAULT-CONS-ROUND7-COMPILES.json','VAULT-CONFIG-ROUND13-COMPILES.json'],'host_fingerprints':fps,'unchanged_gate_reruns':0},indent=2)+'\n')
audits=[]
for a in ['runtime-flat-01','prefix-05']:
 for name,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data['receipts'][a]['stdout.log']):
  audits.append({'theorem':name,'axioms':[x.strip() for x in axs.split(',') if x.strip()]})
old=json.loads((R/'VAULT-CONS-ROUND7-AXIOMS.json').read_text())
external={x for a in audits for x in a['axioms']}-{ 'propext','Classical.choice','Quot.sound'}
mapping=[x for x in old['external_axioms'] if x['axiom'] in external]
unmapped=external-{x['axiom'] for x in mapping}
(R/'VAULT-CONS-ROUND10-AXIOMS.json').write_text(json.dumps({'audits':audits,'accepted_external_mapping_source':'VAULT-CONS-ROUND7-AXIOMS.json','external_axioms':mapping,'unmapped_or_forbidden':sorted(unmapped)},indent=2)+'\n')
print('Audits',len(audits),'unmapped',sorted(unmapped),'reused',len(previous),'changed',[(p,v) for p,v in fps.items() if v.get('match_previous') is False])
for a,_ in attempts:
 r=data['receipts'][a]
 print(a,r.get('exit','').strip(),re.search('Elapsed.*',r.get('time.log','')).group(0),re.search('Maximum resident.*',r.get('time.log','')).group(0))
assert not unmapped
assert all(x['match_previous'] for x in fps.values() if 'match_previous' in x)
