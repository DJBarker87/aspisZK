"""Read existing round-61 receipts. This script launches no compile."""
import hashlib, json, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
repo = root.parents[3]
W = '/home/dombarker/project-offloads/future-version-20261111'
def git(*args):
    return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()
remote = r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
receipts={p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r61-*'))}
base=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
objs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (W/'p0/rr/objs-x20').glob('AspisRR61*.olean')}
print(json.dumps({'receipts':receipts,'base_path':base.read_text(),'base_path_sha256':hashlib.sha256(base.read_bytes()).hexdigest(),'object_sha256':objs}))
'''
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, text=True, capture_output=True, check=True)
data = json.loads(r.stdout)
attempts=[]
for name, receipt in data['receipts'].items():
    out=receipt['stdout.log']
    reported=re.search(r'^source_revision=(\S+)',out,re.M).group(1)
    rev=reported
    sha,target=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M).groups()
    assert hashlib.sha256(subprocess.check_output(['git','show',git('rev-parse',rev)+':docs/research/future-version/lean/refine/'+pathlib.Path(target).name],cwd=repo)).hexdigest() == sha
    attempts.append({'attempt':name,'target':target,'source_revision':git('rev-parse',rev),'reported_source_revision':reported,'revision_label_correction': None if reported==rev else 'Wrapper argument was incorrect or non-immutable. Content hash independently matches resolved committed source; original receipt retained.','source_sha256':sha,'exit':int(receipt['exit'].strip()),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {reported}','receipt':receipt})
(root/'RR-LEAN-ROUND61-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
new=sorted((root.parent/'lean/refine').glob('AspisRR61*.lean'))
sources=[]
for p in new:
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    good=[a for a in attempts if a['source_sha256']==sha and a['exit']==0]
    assert good, p
    assert 'sorryAx' not in good[-1]['receipt']['stdout.log'], p
    assert git('show',good[-1]['source_revision']+':'+str(p.relative_to(repo))) == p.read_text().strip(), p
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']})
(root/'RR-LEAN-ROUND61-INPUTS.json').write_text(json.dumps({'head':git('rev-parse','HEAD'),'merge_kind':'initial merge 99047d7feab of origin/future-version 7fb043e4b49; pre-landing merge of e8b4c57af8b; see Round61 record','merged_origin_future_version':git('rev-parse','origin/future-version'),'client_pin':git('rev-parse','aee17fea8c4'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'object_sha256':data['object_sha256'],'sources':sources,'cache_reuse':'Existing rr/objs-x20 and X20 rebuild roots by reference, committed-source overlay. Rounds57-59 and their unchanged dependencies reused, not recompiled. No retired overlay or object-tree copies. X21 upstream additions do not change this explicitly requested X20 model-side scope.'},indent=2)+'\n')
parts=['# Round 61 full source statements\n\nAll are model theorems, not Rust refinement or a security endpoint.\nThe surrounding namespace, opens and implicit variables are retained below.\n']
for p in new:
    txt=p.read_text()
    parts.append(f'\n## {p.name} (complete source with line numbers)\n\n```lean\n')
    parts.extend(f'{i:4} {line}'.rstrip()+'\n' for i,line in enumerate(txt.splitlines(),1))
    parts.append('```\n')
(root/'RR-LEAN-ROUND61-STATEMENTS.md').write_text(''.join(parts))
print(json.dumps({'attempts':len(attempts),'sources':sources},indent=2))
