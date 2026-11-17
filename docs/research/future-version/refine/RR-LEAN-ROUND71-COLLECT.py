"""Collect existing capped receipts only; never launches Lean."""
import hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent
repo=root.parents[3]
W='/home/dombarker/project-offloads/future-version-20261111'
def git(*args):
    return subprocess.check_output(['git',*args],cwd=repo,text=True).strip()
remote=r'''
import hashlib,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
p=W/'p0/rebuild-x20/final/lean_path_verifier_bind.txt'
print(json.dumps({'receipts':{p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r71-*'))},'objects':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (W/'p0/rr/objs-x20').glob('AspisRR71*.olean')},'footprint': '53 MiB at final compile', 'base_path':p.read_text(),'base_path_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=remote,text=True,capture_output=True,check=True)
data=json.loads(r.stdout)
attempts=[]
for name,receipt in data['receipts'].items():
    out=receipt['stdout.log']
    revision=re.search(r'^source_revision=(\S+)',out,re.M)
    source=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M)
    assert revision and source, name
    rev=revision.group(1)
    sha,target=source.groups()
    path='docs/research/future-version/lean/refine/'+pathlib.Path(target).name
    assert hashlib.sha256(subprocess.check_output(['git','show',rev+':'+path],cwd=repo)).hexdigest()==sha
    attempts.append({'attempt':name,'target':target,'source_revision':git('rev-parse',rev),'source_sha256':sha,'exit':int(receipt['exit']),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev}','receipt':receipt})
(root/'RR-LEAN-ROUND71-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
sources=[]
for p in sorted((root.parent/'lean/refine').glob('AspisRR71*.lean')):
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    good=[a for a in attempts if a.get('source_sha256')==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']]
    assert good,p
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']})
audited=['AspisRR70CarrierTransport.lean','AspisRR70AcceptedCarrier.lean','AspisRR69PositionInterface.lean','AspisRR69AcceptedPositions.lean','AspisRR42InstanceProvenance.lean','AspisRR23Completion.lean','AspisRR23Targets.lean','AspisRRS2Plus.lean','AspisRR44CoverageKernel.lean','AspisRR56SemanticEvents.lean','AspisRR56ExperimentAttachment.lean','AspisRR59MissingInterpretation.lean','AspisRR61AcceptedWitness.lean','AspisRR64MissingLabelSHA2.lean','AspisRR65AllOpeningCoverage.lean','AspisRR67DuplicateHonestLeaf.lean','AspisRR68SavesStructured.lean','Instrumented.lean','LeafInstance.lean','Provenance.lean']
client_path='crates/aspis-r1-cost-probe/src/prover.rs'
client_sha=hashlib.sha256(subprocess.check_output(['git','show','aee17fea8c4:'+client_path],cwd=repo)).hexdigest()
reuse_path=root/'RR-LEAN-ROUND42-INPUTS.json'
(root/'RR-LEAN-ROUND71-REUSE.json').write_text(json.dumps({'numerical_record':str(reuse_path.relative_to(repo)),'sha256':hashlib.sha256(reuse_path.read_bytes()).hexdigest(),'scope':'Reused exact integer binomial values and decimal logs at k=8,42,43; no numeric gate rerun, no Lean probability credit.','client_source':{'pin':git('rev-parse','aee17fea8c4'),'path':client_path,'sha256':client_sha,'inspection':'prover.rs:465-475, 501-517, 586-600. Read-only; not a structured-stream source attachment.'}},indent=2)+'\n')
(root/'RR-LEAN-ROUND71-INPUTS.json').write_text(json.dumps({'head':git('rev-parse','HEAD'),'initial_origin_future_version':git('rev-parse','aee8a502b3f'),'initial_merge':'fast-forward 8f515bd857d..aee8a502b3f','client_pin':git('rev-parse','aee17fea8c4'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'sources':sources,'audited_sources':{f:hashlib.sha256((root.parent/'lean/refine'/f).read_bytes()).hexdigest() for f in audited},'objects':data['objects'],'source_envelope':'SourceOpeningBudget is the newly explicit syntactic occurrence-count formulation of the brief-named fixed honest-call source envelope; retained for client attachment. It is stronger than S2+ distinct-address accounting, not derived from it or HonestCodeWellFormed3. No numeric k policy is source-discharged.','cache_reuse':'Fresh-environment rr/objs-x20 overlay seeded earlier from committed sources; unchanged dependencies reused by reference. Three new modules compiled in dependency order. No retired overlay or object copies. No emitted module consumed.'},indent=2)+'\n')
parts=['# Round 71 complete statements and hypothesis audit\n\n']
parts.append('All statements below are model theorems. No emitted-code refinement, client conformance, conditional Q22 law, probability bound, join or endpoint is established.\n\n')
parts.append('All hypotheses are explicit in the full sources below. OpeningBudget counts opening EVENT occurrences in the entire erased SRun, not a coverage-set cardinality. It is the brief-named source-envelope precondition in newly explicit syntactic form, retained for client attachment. SourceOpeningBudget universally applies it to the same code on completed histories. This is stronger than the distinct-address S2+ bound and not a consequence of HonestCodeWellFormed3; the local diagnostic establishes that the address bound alone does not imply the occurrence budget. BudgetVisits is a proof-local traversal derived by operational_budgets. historical_cap and historical_counting take the per-run syntactic budget and no other Prop premise. policy_cap/query42/target8/policy_counting additionally take the numeric ownership policy explicitly named in the brief, solely as an implication, not a discharged wallet fact. union_exact/raw_union_exact/position_mem have no Prop premise. per_call_positions/per_call_raw take the local syntactic budget. accepted_cap retains all accepted_carrier premises (honest source, provider, conditional table law, total-first-read budget, reused acceptance, and exclusions of MissingLabelSHA2, Collision and DuplicateHonestLeaf) and adds only the newly explicit brief-named SourceOpeningBudget. No Reuse/Outside exclusion is added. budget traversal lemmas take the shown head/tail traversal or TableAgrees induction inputs, all discharged by operational_budgets. No uniformity, freshness, metadata association, no-conflict or root/instance uniqueness premise is added. No actual sampler law, wallet k bound, or probability mass law is claimed.\n\n')
for p in sorted((root.parent/'lean/refine').glob('AspisRR71*.lean')):
    parts.append(f'## {p.name}\n\n```lean\n')
    parts.extend(f'{i:4} {line}\n' for i,line in enumerate(p.read_text().splitlines(),1))
    parts.append('```\n\n')
(root/'RR-LEAN-ROUND71-STATEMENTS.md').write_text(''.join(parts))
for a in attempts:
    t=a['receipt']['time.log']
    print(a['attempt'],a.get('source_revision','launcher')[:11],a['exit'],re.search(r'Elapsed .*: (\S+)',t).group(1),re.search(r'Maximum resident set size \(kbytes\): (\d+)',t).group(1),re.search(r'Swaps: (\d+)',t).group(1))
print('FINAL',json.dumps(sources,indent=2))
for s in sources:
    a=next(a for a in attempts if a['attempt']==s['successful_attempt'])
    print('\n'.join(l for l in a['receipt']['stdout.log'].splitlines() if 'depends on axioms' in l))
