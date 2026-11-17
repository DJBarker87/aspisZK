"""Collect round-80 evidence; never launches a compiler."""
import hashlib, json, pathlib, re, subprocess

root = pathlib.Path(__file__).resolve().parent
repo = root.parents[3]
W = '/home/dombarker/project-offloads/future-version-20261111'

def git(*args):
    return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()

remote = r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
receipts={p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r80-*'))}
base=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
sources={name:{'path':str(W/'x6/ported-src'/name),'sha256':hashlib.sha256((W/'x6/ported-src'/name).read_bytes()).hexdigest(),'text':(W/'x6/ported-src'/name).read_text()} for name in ['AllAddressCollision.lean','AllAddressCollisionTrace.lean','BinRawByteCollisionTargets.lean','BinCombinedMerkleCollision.lean']}
print(json.dumps({'receipts':receipts,'base_path':base.read_text(),'base_path_sha256':hashlib.sha256(base.read_bytes()).hexdigest(),'model_sources':sources}))
'''
r = subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'], input=remote, text=True, capture_output=True, check=True)
data = json.loads(r.stdout)
attempts = []
for name, receipt in data['receipts'].items():
    out = receipt['stdout.log']
    rev = git('rev-parse',re.search(r'^source_revision=(\S+)',out,re.M).group(1))
    sha,target = re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M).groups()
    path = 'docs/research/future-version/lean/refine/'+pathlib.Path(target).name
    committed = subprocess.check_output(['git','show',rev+':'+path],cwd=repo)
    assert hashlib.sha256(committed).hexdigest() == sha
    attempts.append({'attempt':name,'target':target,'source_revision':rev,'source_sha256':sha,
      'exit':int(receipt['exit'].strip()),'hold_checked':True,
      'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),
      'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev[:11]}',
      'receipt':receipt})
(root/'RR-LEAN-ROUND80-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
new = sorted((root.parent/'lean/refine').glob('AspisRR80*.lean'))
sources = []
for p in new:
    sha = hashlib.sha256(p.read_bytes()).hexdigest()
    good = [a for a in attempts if a['source_sha256']==sha and a['exit']==0]
    assert good and 'sorryAx' not in good[-1]['receipt']['stdout.log']
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,
      'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']})
(root/'RR-LEAN-ROUND80-INPUTS.json').write_text(json.dumps({
  'head_at_collection':git('rev-parse','HEAD'),
  'initial_merge':{'command':'git merge origin/future-version','exit':0,'kind':'ort merge',
    'from':'324dcb8a2ef','to':git('rev-parse','4dd7674a9de'),
    'merged_head':git('rev-parse','26e54f16518'), 'kind':'ort merge'},
  'client_pin':git('rev-parse','aee17fea8c4'),
  'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],
  'sources':sources,'model_sources':data['model_sources'],
  'cache_reuse':'rr/objs-x20 and X20 rebuild roots by reference; no retired overlay or copied objects; no Pool emission imported directly',
  'host_lane_footprint':'59M after focused compiles',
  'local_dependencies':{str(p.relative_to(repo)):hashlib.sha256(p.read_bytes()).hexdigest() for p in (root.parent/'lean/refine').glob('AspisRR*.lean') if p.name in ['AspisRR56SemanticEvents.lean','AspisRR54RootsBuilt.lean','AspisRR50TreeCoverage.lean','AspisRR77TranscriptChained.lean','AspisRRGame.lean','AspisRR68SavesStructured.lean']},
  'reviews':{p:hashlib.sha256((repo/p).read_bytes()).hexdigest() for p in [
    'docs/research/future-version/refine/RR-LEAN-ROUND21.md',
    'docs/research/future-version/refine/RR-LEAN-ROUND79-ROUTE.md']}
},indent=2)+'\n')
parts = ['# Round 80 complete source statements\n\nAll results are model helpers or local diagnostics; no source refinement or Outside-or-Coll root descent is claimed.\n']
for p in new:
    parts.append(f'\n## {p.name}\n\n```lean\n')
    parts.extend(f'{i:4} {line}\n' for i,line in enumerate(p.read_text().splitlines(),1))
    parts.append('```\n')
(root/'RR-LEAN-ROUND80-STATEMENTS.md').write_text(''.join(parts))
(root/'RR-LEAN-ROUND80-AXIOMS.json').write_text(json.dumps({
 'final': [{'source':s['path'], 'sha256':s['sha256'],
  'attempt':s['successful_attempt'],
  'output': re.findall(r"'[^']+' depends on axioms: \[[^\]]*\]", next(a for a in attempts if a['attempt']==s['successful_attempt'])['receipt']['stdout.log'], re.S)} for s in sources]
},indent=2)+'\n')
print(json.dumps({'sources':sources,'attempts':len(attempts)},indent=2))
