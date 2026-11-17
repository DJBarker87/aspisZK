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
print(json.dumps({'receipts':{p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r73-*'))},'objects':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (W/'p0/rr/objs-x20').glob('AspisRR73*.olean')},'footprint': 'under 3 GB; measured in final record', 'base_path':p.read_text(),'base_path_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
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
    committed_bytes=subprocess.check_output(['git','show',rev+':'+path],cwd=repo)
    exact=hashlib.sha256(committed_bytes).hexdigest()==sha
    assert exact or hashlib.sha256(committed_bytes+b'\n').hexdigest()==sha
    upload_note='exact committed bytes' if exact else 'upload added one trailing newline; retained receipt, not final source-hash evidence'
    attempts.append({'upload_note':upload_note,'attempt':name,'target':target,'source_revision':git('rev-parse',rev),'source_sha256':sha,'exit':int(receipt['exit']),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev}','receipt':receipt})
(root/'RR-LEAN-ROUND73-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
sources=[]
for p in sorted((root.parent/'lean/refine').glob('AspisRR73*.lean')):
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    good=[a for a in attempts if a.get('source_sha256')==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']]
    assert good,p
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']})
audited=['AspisRR72ChronologicalCandidates.lean','AspisRR72PriorCutAudit.lean','AspisRR57OccurrenceStream.lean','AspisRR58HistoricalCuts.lean','AspisRR71AcceptedCap.lean','AspisRR71HistoricalCap.lean','AspisRR71SourceEnvelope.lean','AspisRR69PositionInterface.lean','AspisRR69AcceptedPositions.lean','AspisRR44CoverageKernel.lean','AspisRR28SemanticPaid.lean','AspisRR26VisitTrace.lean','AspisRR26OperationalVisits.lean','AspisRR56SemanticEvents.lean','AspisRR56EventDiagnostics.lean','AspisRRCampaignAccounting.lean','AspisRRFinalTranscriptClassifier.lean','AspisRRKSSelectedScan.lean']
(root/'RR-LEAN-ROUND73-INPUTS.json').write_text(json.dumps({'head':git('rev-parse','HEAD'),'initial_origin_future_version':git('rev-parse','aadf960262d'),'initial_merge':'fast-forward acdee618f5f..aadf960262d','client_pin':git('rev-parse','aee17fea8c4'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'sources':sources,'audited_sources':{f:hashlib.sha256((root.parent/'lean/refine'/f).read_bytes()).hexdigest() for f in audited},'objects':data['objects'],'scope':'Partial obligation 8 only. Actual row31 chain and first-definition attachment to strict cuts; no pre-answer instance selector, prior coverage, or Q_H+1 charge attachment. No new source premise or accepted-context counterexample. Obligations 9-13, joins and endpoint out of scope.','cache_reuse':'Existing fresh-X20 rr/objs-x20 overlay and base roots reused by reference; no retired overlay, object copying, or emitted module consumed.'},indent=2)+'\n')
parts=['# Round 73 complete statements and hypothesis audit\n\n']
parts.append('Obligation 8 remains OPEN. These are deterministic operational model read/cut attachments, not a pre-draw instance selector, accepted coverage transport to prior inventories, probability law, source refinement, join, or endpoint. Full definitions and theorem statements follow, including every premise.\n\n')
parts.append('indexed_cut takes an actual cut lookup. read_attachment takes an actual read lookup. occurrence_cut and occurrence_information take actual cut membership and an explicit non-simulator origin; this is necessary because Round57 represents simulator reads inside completed structured calls, not outside cells. opened_cap takes an actual cut lookup and the existing Round71 per-invocation OpeningBudget. transcript_query_attachment and first_transcript_query take only membership in the actual row31 sampler-chain read list, not an independently supplied transcript decoder. The input outcome and chain are computed from G and H. No theorem adds honest-code, provider, challenge-law, prior-coverage or pre-answer-selection assumptions. All remaining parameters are DATA.\n\n')
for p in sorted((root.parent/'lean/refine').glob('AspisRR73*.lean')):
    parts.append(f'## {p.name}\n\n```lean\n')
    parts.extend(f'{i:4} {line}\n' for i,line in enumerate(p.read_text().splitlines(),1))
    parts.append('```\n\n')
(root/'RR-LEAN-ROUND73-STATEMENTS.md').write_text(''.join(parts))
for a in attempts:
    t=a['receipt']['time.log']
    print(a['attempt'],a.get('source_revision','launcher')[:11],a['exit'],re.search(r'Elapsed .*: (\S+)',t).group(1),re.search(r'Maximum resident set size \(kbytes\): (\d+)',t).group(1),re.search(r'Swaps: (\d+)',t).group(1))
print('FINAL',json.dumps(sources,indent=2))
for s in sources:
    a=next(a for a in attempts if a['attempt']==s['successful_attempt'])
    print('\n'.join(l for l in a['receipt']['stdout.log'].splitlines() if 'depends on axioms' in l))
