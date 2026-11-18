#!/usr/bin/env python3
"""Collect existing receipts; do not launch compiles or evaluate concrete trees."""
import subprocess,json,hashlib,re,shlex
from pathlib import Path
OUT=Path(__file__).resolve().parent
SRC=OUT.parent/'lean/refine'
W='/home/dombarker/project-offloads/future-version-20261111'
HOST='dombarker@100.108.41.90'
remote="import pathlib,json; root=pathlib.Path("+repr(W+'/receipts')+"); print(json.dumps({p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted(root.glob('rr-r89-*'))}))"
receipts=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes',HOST,'python3 -c '+shlex.quote(remote)],text=True))
attempts=[]; final={}; statements=['# Round 89 exact statements and proofs\n\nAll are authored model results. No emitted refinement or client conformance is claimed.\n']
for name,receipt in receipts.items():
 log=receipt['stdout.log']; tm=receipt['time.log']
 rev=subprocess.check_output(['git','rev-parse',re.search(r'source_revision=(.*)',log).group(1)],text=True).strip()
 digest,module=re.search(r'([0-9a-f]{64})  .*?/([^/]+)\.lean',log).groups()
 path='docs/research/future-version/lean/refine/'+module+'.lean'
 data=subprocess.check_output(['git','show',rev+':'+path])
 assert hashlib.sha256(data).hexdigest()==digest
 entry=dict(attempt=name,target=module+'.lean',source_revision=rev,source_sha256=digest,
   command=f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {module} {rev}',
   exit=int(receipt['exit'].strip()),wall=re.search(r'Elapsed \(wall clock\) time.*?: (.*)',tm).group(1),
   peak_rss_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',tm).group(1)),
   swap=int(re.search(r'Swaps: (\d+)',tm).group(1)),LEAN_PATH=re.search(r'LEAN_PATH=(.*)',log).group(1),
   HOLD='Absent before launch; wrapper rechecked before lean',receipts=receipt)
 attempts.append(entry)
 if entry['exit']==0:
  assert 'sorryAx' not in log
  assert data==(SRC/(module+'.lean')).read_bytes()
  final[module]=dict(sha256=digest,successful_attempt=name)
for path in sorted(SRC.glob('AspisRR89*.lean')):
 data=path.read_bytes(); digest=hashlib.sha256(data).hexdigest()
 assert final[path.stem]['sha256']==digest
 text=data.decode(); thms=re.findall(r'^theorem (\w+)',text,re.M)
 assert set(thms)==set(re.findall(r'^#print axioms (\w+)',text,re.M)),path
 statements.append('\n## '+path.name+'\n\nSHA256 '+digest+'\n\n```lean\n'+'\n'.join(f'{i}: {line}' for i,line in enumerate(text.splitlines(),1))+'\n```\n')
(OUT/'RR-LEAN-ROUND89-COMPILES.json').write_text(json.dumps(dict(attempts=attempts,final=final),indent=2)+'\n')
(OUT/'RR-LEAN-ROUND89-STATEMENTS.md').write_text(''.join(statements))
(OUT/'RR-LEAN-ROUND89-AXIOMS.json').write_text(json.dumps({m:re.findall(r"'AspisRR.Round89.[^\n]+",receipts[v['successful_attempt']]['stdout.log']) for m,v in final.items()},indent=2)+'\n')
pin='aee17fea8c4c1a015fe04de70cef1a283be2519e'
prior=json.loads((OUT/'RR-LEAN-ROUND87-INPUTS.json').read_text())
paths={i['path'] for i in prior['sources']}
paths.update(['crates/aspis-core/src/r0/mod.rs','crates/aspis-r1-cost-probe/src/host_commitment.rs'])
ranges={'crates/aspis-r1-cost-probe/src/multiproof.rs':[(15,45),(460,479)],
'crates/aspis-core/src/r0/mod.rs':[(29,36)],
'crates/aspis-r1-cost-probe/src/host_commitment.rs':[(119,162)],
'crates/aspis-r1-cost-probe/src/prover.rs':[(451,460),(567,585)]}
sources=[]
for path in sorted(paths):
 data=subprocess.check_output(['git','show',pin+':'+path]); lines=data.decode().splitlines()
 old=next((i for i in prior['sources'] if i['path']==path),None)
 if old: assert hashlib.sha256(data).hexdigest()==old['sha256']
 sources.append(dict(path=path,sha256=hashlib.sha256(data).hexdigest(),verification='Fresh git show at client pin',excerpts=[dict(start=a,end=b,numbered='\n'.join(f'{i}: {lines[i-1]}' for i in range(a,b+1))) for a,b in ranges.get(path,[])]))
model={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(SRC.glob('AspisRR89*.lean'))}
(OUT/'RR-LEAN-ROUND89-INPUTS.json').write_text(json.dumps(dict(client_pin=pin,sources=sources,new_model=model,
 initial_merge=dict(before='aa38595511c',after='21d4a351d7d',exit=0,kind='fast-forward'),
 final_refresh=dict(target='21d4a351d7d',exit=0,result='Already up to date'),
 source_scope='No emitted code imported directly. Emission hashes not claimed as freshly checked; no emission refinement credit.'),indent=2)+'\n')
print(json.dumps(dict(attempts=len(attempts),final_modules=len(final),final_audits=sum(len(v) for v in json.loads((OUT/'RR-LEAN-ROUND89-AXIOMS.json').read_text()).values()),failed_attempts=[a['attempt'] for a in attempts if a['exit']!=0]),indent=2))
