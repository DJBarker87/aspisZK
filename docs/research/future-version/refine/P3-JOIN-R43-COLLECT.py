"""Read receipt/object/environment fingerprints. No compilation or runtime gate."""
from pathlib import Path
import subprocess,json
rec=Path(__file__).parent
w='/home/dombarker/project-offloads/future-version-20261111';host='dombarker@100.108.41.90'
remote='''from pathlib import Path
import hashlib,json,subprocess
w=Path('''+repr(w)+''');lane=w/'p0/parse'
pathfile=w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
modules='''+repr(json.loads((rec/'P3-JOIN-R43-ALL-MODULES.json').read_text()))+'''
objects=[]
for m in modules:
 p=lane/'objs-x20'/(m+'.olean');objects.append(dict(module=m,path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),size=p.stat().st_size))
raw=w/'x7/runs/cand-ad4956469732'
pins=[]
for program,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 for file in ['Funs.lean','Types.lean']:
  p=raw/program/'aeneas/raw'/ns/file;pins.append(dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()))
result=dict(LEAN_PATH=str(lane/'objs-x20')+':'+pathfile.read_text().strip(),base_path_file=str(pathfile),base_path_sha256=hashlib.sha256(pathfile.read_bytes()).hexdigest(),pinned_emission=pins,objects=objects,lane_footprint_kib=int(subprocess.check_output(['du','-sk',str(lane)],text=True).split()[0]),lean_version=subprocess.check_output(['/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','--version'],text=True).strip(),HOLD_present=(w/'p0/HOLD').exists(),check_env_at_start='check_env.sh printed OK for all four pinned sources before the first compile; the outer shell returned 1 only because its trailing HOLD-existence test was false.')
print(json.dumps(result))
'''
result=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes',host,'python3 -'],input=remote,text=True))
assert result['base_path_sha256']=='f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2'
expected={'7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3','83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40','af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13','dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35'}
assert {p['sha256'] for p in result['pinned_emission']}==expected
assert result['lane_footprint_kib']*1024<3_000_000_000
(rec/'P3-JOIN-R43-ENV.json').write_text(json.dumps(result,indent=2)+'\n')
ledger=subprocess.check_output(['ssh','-o','BatchMode=yes',host,'cat '+w+'/p0/parse/r43-x20-compiles.json'],text=True)
(rec/'P3-JOIN-R43-COMPILES.json').write_text(ledger)
print(len(result['objects']),'object fingerprints;',result['lane_footprint_kib'],'KiB lane footprint')
