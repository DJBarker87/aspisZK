"""Collect round-82 existing receipts and pinned inputs; launches no compile."""
import hashlib, json, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
repo = root.parents[3]
W = '/home/dombarker/project-offloads/future-version-20261111'
def git(*args):
    return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()
remote = r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
receipts={p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r82-classification-*'))}
base=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
print(json.dumps({'receipts':receipts,'base_path':base.read_text(),'base_path_sha256':hashlib.sha256(base.read_bytes()).hexdigest()}))
'''
r = subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=remote,text=True,capture_output=True,check=True)
data=json.loads(r.stdout)
attempts=[]
for name,receipt in data['receipts'].items():
    out=receipt['stdout.log']
    rev=re.search(r'^source_revision=(\S+)',out,re.M).group(1)
    sha,target=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M).groups()
    path='docs/research/future-version/lean/refine/'+pathlib.Path(target).name
    source=subprocess.check_output(['git','show',rev+':'+path],cwd=repo)
    assert hashlib.sha256(source).hexdigest()==sha
    attempts.append({'attempt':name,'target':target,'source_revision':git('rev-parse',rev),'source_sha256':sha,'exit':int(receipt['exit'].strip()),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev}','receipt':receipt})
(root/'RR-LEAN-ROUND82-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
p=repo/'docs/research/future-version/lean/refine/AspisRR82ReadClassificationAudit.lean'
sha=hashlib.sha256(p.read_bytes()).hexdigest()
good=[a for a in attempts if a['source_sha256']==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']]
assert good
paths=['crates/aspis-r1-cost-probe/src/'+f for f in ['prover.rs','r1_wire.rs','transcript.rs','host_commitment.rs','multiproof.rs','host_semantic.rs']]
paths+=['crates/aspis-core/src/state_only_private_merkle.rs','crates/aspis-prover/src/state_only_entropy.rs','crates/aspis-prover/src/state_only_hiding.rs']
snapshots=[]
for path in paths:
    src=subprocess.check_output(['git','show','aee17fea8c4:'+path],cwd=repo)
    snapshots.append({'path':path,'sha256':hashlib.sha256(src).hexdigest(),'source':src.decode()})
(root/'RR-LEAN-ROUND82-INPUTS.json').write_text(json.dumps({'merged_origin_first':{'command':'git merge origin/future-version','exit':0,'before':git('rev-parse','8e20badea05'),'after':git('rev-parse','ae74f7f7417'),'kind':'fast-forward'},'client_pin':git('rev-parse','aee17fea8c4'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'sources':[{'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']}],'source_snapshots':snapshots,'reuse':'Existing fresh rr/objs-x20 and X20 rebuild roots by reference; Round81 and dependencies not recompiled. No retired overlay or copied object tree.'},indent=2)+'\n')
s=p.read_text()
(root/'RR-LEAN-ROUND82-STATEMENTS.md').write_text('# Round 82 exact diagnostic statements\n\nComplete numbered source. All are authored-model audit theorems; no client refinement.\nNo proposition-valued hypotheses. The relation R is arbitrary data of the indicated type, not assumed to hold.\nThe universal implication negated in classification_alone_insufficient is the proposition being refuted.\n\n```lean\n'+''.join(f'{i:4} {line}\n' for i,line in enumerate(s.splitlines(),1))+'```\n')
print(json.dumps({'sources':sha,'successful_attempt':good[-1]['attempt'],'attempts':len(attempts)},indent=2))
