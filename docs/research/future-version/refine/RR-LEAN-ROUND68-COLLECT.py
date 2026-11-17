"""Read existing round-68 receipts; never launches a compile."""
import hashlib, json, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
repo = root.parents[3]
W = '/home/dombarker/project-offloads/future-version-20261111'
def git(*args):
    return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()
remote = r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
receipts={p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r68-*'))}
base=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
print(json.dumps({'receipts':receipts,'base_path':base.read_text(),'base_path_sha256':hashlib.sha256(base.read_bytes()).hexdigest()}))
'''
r = subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'], input=remote, text=True, capture_output=True, check=True)
data=json.loads(r.stdout)
attempts=[]
for name,receipt in data['receipts'].items():
    out=receipt['stdout.log']
    rev=re.search(r'^source_revision=(\S+)',out,re.M).group(1)
    sha,target=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M).groups()
    path='docs/research/future-version/lean/refine/'+pathlib.Path(target).name
    assert hashlib.sha256(subprocess.check_output(['git','show',rev+':'+path],cwd=repo)).hexdigest()==sha
    attempts.append({'attempt':name,'target':target,'source_revision':rev,'source_sha256':sha,'exit':int(receipt['exit'].strip()),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev}','receipt':receipt})
(root/'RR-LEAN-ROUND68-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
p=root.parent/'lean/refine/AspisRR68SavesStructured.lean'
sha=hashlib.sha256(p.read_bytes()).hexdigest()
good=[a for a in attempts if a['source_sha256']==sha and a['exit']==0]
assert good and 'sorryAx' not in good[-1]['receipt']['stdout.log']
sources=[{'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']}]
audited=['LeafInstance.lean','Instrumented.lean','Provenance.lean','AspisRR54RootsBuilt.lean','AspisRR56SemanticEvents.lean','AspisRR65AllOpeningCoverage.lean','AspisRR67DuplicateHonestLeaf.lean']
client=['crates/aspis-core/src/state_only_private_merkle.rs','crates/aspis-r1-cost-probe/src/host_commitment.rs','crates/aspis-r1-cost-probe/src/prover.rs']
(root/'RR-LEAN-ROUND68-INPUTS.json').write_text(json.dumps({'head':git('rev-parse','HEAD'),'merged_origin_future_version':'11030b917325c0bfd96c601c3b8e05bfbcf597c2','merge_commit':git('log','--merges','-1','--format=%H'),'client_pin':git('rev-parse','aee17fea8c4'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'sources':sources,'audited_sources':{f:hashlib.sha256((p.parent/f).read_bytes()).hexdigest() for f in audited},'client_source_blobs':{f:hashlib.sha256(subprocess.check_output(['git','show','aee17fea8c4:'+f],cwd=repo)).hexdigest() for f in client},'cache_reuse':'Existing committed-source rr/objs-x20 overlay and exact X20 rebuild roots by reference. Rounds47-67 unchanged dependencies not recompiled. No retired overlay/object copies.'},indent=2)+'\n')
parts=['# Round 68 complete source statements\n\nAll theorems are model statements. None is a source refinement or accepted-game coverage theorem.\n\n']
parts.append('Hypotheses: erased_save takes the syntactic RunSavesStructured and actual erased-save membership. honest_satisfier, observer_violator, saved_forgets_address, diagnostic_structured, safe_second and structured_counterexample have no Prop hypotheses. diagnostic_not_available and diagnostic_log take different-address; diagnostic_wellformed takes label=root and position=0. clean_log takes different addresses, finite output/pred avoidance, all discharged by structured_counterexample. Data arguments and full statements follow. No law, association, coverage, opening-consistency or entropy hypothesis is introduced.\n\n')
parts.append('The newly authorized SavesStructured premise is purely syntactic; HonestCodeWellFormed3 is exactly HonestCodeWellFormed2 ∧ SavesStructured. Its source attachment is pending in structured-stream conformance. The satisfier is emptyCode and the violator is the round-67 observerCode. The concrete diagnostic is only per-call at empty history, with a complete depth-zero tree; it does not instantiate HonestCodeWellFormed3 on a full code family, provider/joint laws, accepted parse/challenges or an 18-level alignment. It does not refute the full-context obligation 5.\n\n')
parts.append(f'## {p.name} (complete source with line numbers)\n\n```lean\n')
parts.extend(f'{i:4} {line}'.rstrip()+'\n' for i,line in enumerate(p.read_text().splitlines(),1))
parts.append('```\n')
(root/'RR-LEAN-ROUND68-STATEMENTS.md').write_text(''.join(parts))
for a in attempts:
    t=a['receipt']['time.log']
    wall=re.search(r'Elapsed .*: (\S+)',t).group(1)
    rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t).group(1)
    swaps=re.search(r'Swaps: (\d+)',t).group(1)
    print(a['attempt'],a['source_revision'][:11],a['exit'],wall,rss,swaps)
print('FINAL',sources)
print(good[-1]['receipt']['stdout.log'])
