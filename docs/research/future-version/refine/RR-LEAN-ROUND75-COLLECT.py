"""Collect existing round-75 evidence; launches no build."""
import hashlib, json, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
repo = root.parents[3]
remote = r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
p=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
src=W/'p0/rebuild-x20/round7/bound/src'
files=['R1LiteralByteSampler.lean','R1LiteralTranscript.lean','R1UnifiedSampler.lean','R1UnifiedSamplerPublic.lean','R1DuplexSamplers.lean','R1QuerySamplerBridge.lean','R1OpeningReseedFrame.lean','AspisRROriginPath.lean']
print(json.dumps({'receipts':{p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r75-*'))},'base_path':p.read_text(),'base_path_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'audited_x20_sources':{f:hashlib.sha256((src/f).read_bytes()).hexdigest() for f in files}}))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'], input=remote,text=True,capture_output=True,check=True)
data=json.loads(r.stdout)
attempts=[]
W='/home/dombarker/project-offloads/future-version-20261111'
for name,receipt in data.pop('receipts').items():
    out=receipt['stdout.log']
    rev=re.search(r'^source_revision=(\S+)',out,re.M).group(1)
    sha,target=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M).groups()
    path='docs/research/future-version/lean/refine/'+pathlib.Path(target).name
    source=subprocess.check_output(['git','show',rev+':'+path],cwd=repo)
    assert hashlib.sha256(source).hexdigest()==sha
    attempts.append({'attempt':name,'target':target,'source_revision':rev,'source_sha256':sha,'exit':int(receipt['exit']),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev}','receipt':receipt})
(root/'RR-LEAN-ROUND75-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
sources=[]
parts=['# Round 75 complete statements\n\nThese are local/model theorems. No honest-origin exclusion or accepted-context counterexample is claimed. Parameters and hypotheses are reproduced in full below.\n\n']
for p in sorted((root.parent/'lean/refine').glob('AspisRR75*.lean')):
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    good=[a for a in attempts if a['source_sha256']==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']]
    assert good,p
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt']})
    parts.append('## '+p.name+'\n\n```lean\n')
    parts.extend(f'{i:4} {line}\n' for i,line in enumerate(p.read_text().splitlines(),1))
    parts.append('```\n\n')
(root/'RR-LEAN-ROUND75-STATEMENTS.md').write_text(''.join(parts))
data['sources']=sources
data['initial_head']='d3d5fb59c32'
data['final_merged_origin_future_version']='1ddf4e3bf13'
data['client_pin']='aee17fea8c4c1a015fe04de70cef1a283be2519e'
(root/'RR-LEAN-ROUND75-INPUTS.json').write_text(json.dumps(data,indent=2)+'\n')
for a in attempts:
    print(a['attempt'],a['exit'],a['source_sha256'])
    print(a['receipt']['time.log'])
    print('\n'.join(l for l in a['receipt']['stdout.log'].splitlines() if 'depends on axioms' in l))
