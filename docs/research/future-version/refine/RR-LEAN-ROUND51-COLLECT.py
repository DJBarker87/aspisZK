"""Read existing round-51 receipts. This script launches no compile."""
import hashlib, json, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
repo = root.parents[3]
W = '/home/dombarker/project-offloads/future-version-20261111'
def git(*args):
    return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()
remote = r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
receipts={p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r51-*'))}
base=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
objs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (W/'p0/rr/objs-x20').glob('AspisRR51*.olean')}
print(json.dumps({'receipts':receipts,'base_path':base.read_text(),'base_path_sha256':hashlib.sha256(base.read_bytes()).hexdigest(),'object_sha256':objs}))
'''
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, text=True, capture_output=True, check=True)
data = json.loads(r.stdout)
attempts=[]
for name, receipt in data['receipts'].items():
    out=receipt['stdout.log']
    rev=re.search(r'^source_revision=(\S+)',out,re.M).group(1)
    sha,target=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M).groups()
    attempts.append({'attempt':name,'target':target,'source_revision':git('rev-parse',rev),'source_sha256':sha,'exit':int(receipt['exit'].strip()),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev}','receipt':receipt})
(root/'RR-LEAN-ROUND51-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
new=sorted((root.parent/'lean/refine').glob('AspisRR51*.lean'))
sources=[]
for p in new:
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    good=[a for a in attempts if a['source_sha256']==sha and a['exit']==0]
    assert good, p
    assert 'sorryAx' not in good[-1]['receipt']['stdout.log'], p
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']})
(root/'RR-LEAN-ROUND51-INPUTS.json').write_text(json.dumps({'head':git('rev-parse','HEAD'),'merge_commit':'d4420f558da','merged_origin_future_version':git('rev-parse','d4420f558da^2'),'client_pin':git('rev-parse','dd3a383a63f'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'object_sha256':data['object_sha256'],'sources':sources,'cache_reuse':'Existing rr/objs-x20 and X20 rebuild roots by reference; no retired objs on LEAN_PATH. Round50 generic authentication, tree coverage, Provenance v2 and R33Run dependencies reused; no copies of object trees.'},indent=2)+'\n')
parts=['# Round 51 full source statements\n\nAll are model theorems, not Rust refinement or a security endpoint.\nThe surrounding namespace, opens and implicit variables are retained below.\n']
for p in new:
    txt=p.read_text(); lines=txt.splitlines()
    parts.append(f'\n## {p.name}\n\n```lean\n')
    for line in lines:
        if line.startswith(('import ','namespace ','open ','variable ','noncomputable ','set_option ')):
            parts.append(line+'\n')
    for m in re.finditer(r'^theorem (\w+)[\s\S]*? := by',txt,re.M):
        line=txt[:m.start()].count('\n')+1
        parts.append(f'\n-- {p.name}:{line}\n'+m.group(0).removesuffix(' := by')+'\n')
    parts.append('```\n')
(root/'RR-LEAN-ROUND51-STATEMENTS.md').write_text(''.join(parts))
print(json.dumps({'attempts':len(attempts),'sources':sources},indent=2))
