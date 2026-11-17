"""Read existing round-57 receipts. This script launches no compile."""
import hashlib, json, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
repo = root.parents[3]
W = '/home/dombarker/project-offloads/future-version-20261111'
def git(*args):
    return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()
remote = r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
receipts={p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r57-*'))}
base=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
objs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (W/'p0/rr/objs-x20').glob('AspisRR57*.olean')}
print(json.dumps({'receipts':receipts,'base_path':base.read_text(),'base_path_sha256':hashlib.sha256(base.read_bytes()).hexdigest(),'object_sha256':objs}))
'''
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, text=True, capture_output=True, check=True)
data = json.loads(r.stdout)
attempts=[]
for name, receipt in data['receipts'].items():
    out=receipt['stdout.log']
    reported=re.search(r'^source_revision=(\S+)',out,re.M).group(1)
    rev={'0e70':'2084d432d41'}.get(reported,reported)
    sha,target=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M).groups()
    assert hashlib.sha256(subprocess.check_output(['git','show',git('rev-parse',rev)+':docs/research/future-version/lean/refine/'+pathlib.Path(target).name],cwd=repo)).hexdigest() == sha
    attempts.append({'attempt':name,'target':target,'source_revision':git('rev-parse',rev),'reported_source_revision':reported,'revision_label_correction': None if reported==rev else 'Wrapper argument was incorrect or non-immutable. Content hash independently matches resolved committed source; original receipt retained.','source_sha256':sha,'exit':int(receipt['exit'].strip()),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {reported}','receipt':receipt})
(root/'RR-LEAN-ROUND57-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
new=sorted((root.parent/'lean/refine').glob('AspisRR57*.lean'))
sources=[]
for p in new:
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    good=[a for a in attempts if a['source_sha256']==sha and a['exit']==0]
    assert good, p
    assert 'sorryAx' not in good[-1]['receipt']['stdout.log'], p
    assert git('show',good[-1]['source_revision']+':'+str(p.relative_to(repo))) == p.read_text().strip(), p
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']})
(root/'RR-LEAN-ROUND57-INPUTS.json').write_text(json.dumps({'head':git('rev-parse','HEAD'),'merge_kind':'initial already up to date at d06dcc26bb6; later merged upstream 6011b0029aa after remote advanced during the run','initial_origin_future_version':git('rev-parse','d06dcc26bb6'),'merged_origin_future_version':git('rev-parse','6011b0029aa'),'late_merge_assessment':'No RR/Provenance source or X20 environment path changes. Upstream Pool pin metadata and VAULT-CONFIG files do not enter these model imports; source-matched X20 validation remains applicable. Client scope remains aee17fea8c4.','client_pin':git('rev-parse','aee17fea8c4'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'object_sha256':data['object_sha256'],'sources':sources,'cache_reuse':'Existing rr/objs-x20 and X20 rebuild roots by reference. Round56/55/54/53/51/50 and Provenance v2 dependencies reused, not recompiled. No retired overlay, no object-tree copies.'},indent=2)+'\n')
parts=['# Round 57 full source statements\n\nAll are model theorems, not Rust refinement or a security endpoint.\nThe surrounding namespace, opens and implicit variables are retained below.\n']
for p in new:
    txt=p.read_text()
    parts.append(f'\n## {p.name} (complete source with line numbers)\n\n```lean\n')
    parts.extend(f'{i:4} {line}\n' for i,line in enumerate(txt.splitlines(),1))
    parts.append('```\n')
(root/'RR-LEAN-ROUND57-STATEMENTS.md').write_text(''.join(parts))
print(json.dumps({'attempts':len(attempts),'sources':sources},indent=2))
