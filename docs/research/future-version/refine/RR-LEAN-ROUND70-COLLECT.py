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
print(json.dumps({'receipts':{p.name:{f.name:f.read_text() for f in p.iterdir() if f.is_file()} for p in sorted((W/'receipts').glob('rr-r70-*'))},'base_path':p.read_text(),'base_path_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=remote,text=True,capture_output=True,check=True)
data=json.loads(r.stdout)
attempts=[]
for name,receipt in data['receipts'].items():
    out=receipt['stdout.log']
    revision=re.search(r'^source_revision=(\S+)',out,re.M)
    source=re.search(r'^([0-9a-f]{64})  (\S+\.lean)$',out,re.M)
    if not revision or not source:
        assert name=='rr-r70-visible-2' and int(receipt['exit'])!=0
        attempts.append({'attempt':name,'exit':int(receipt['exit']),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh AspisRR70VisibleSave','failure':'Missing revision argument: set -u stopped wrapper before Lean. No compile evidence. Corrected launcher is rr-r70-visible-3.','hold_checked':True,'receipt':receipt})
        continue
    rev=revision.group(1)
    sha,target=source.groups()
    path='docs/research/future-version/lean/refine/'+pathlib.Path(target).name
    assert hashlib.sha256(subprocess.check_output(['git','show',rev+':'+path],cwd=repo)).hexdigest()==sha
    attempts.append({'attempt':name,'target':target,'source_revision':git('rev-parse',rev),'source_sha256':sha,'exit':int(receipt['exit']),'hold_checked':True,'LEAN_PATH':re.search(r'^LEAN_PATH=(.*)$',out,re.M).group(1),'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {name} 180 bash {W}/p0/rr/rr50-compile.sh {pathlib.Path(target).stem} {rev}','receipt':receipt})
(root/'RR-LEAN-ROUND70-COMPILES.json').write_text(json.dumps({'attempts':attempts},indent=2)+'\n')
sources=[]
for p in sorted((root.parent/'lean/refine').glob('AspisRR70*.lean')):
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    good=[a for a in attempts if a.get('source_sha256')==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']]
    assert good,p
    sources.append({'path':str(p.relative_to(repo)),'sha256':sha,'successful_attempt':good[-1]['attempt'],'source_revision':good[-1]['source_revision']})
audited=['AspisRR44CoverageKernel.lean','AspisRR56SemanticEvents.lean','AspisRR56ExperimentAttachment.lean','AspisRR59MissingInterpretation.lean','AspisRR61AcceptedWitness.lean','AspisRR64MissingLabelSHA2.lean','AspisRR65AllOpeningCoverage.lean','AspisRR67DuplicateHonestLeaf.lean','AspisRR68SavesStructured.lean','Instrumented.lean','LeafInstance.lean','Provenance.lean']
(root/'RR-LEAN-ROUND70-INPUTS.json').write_text(json.dumps({'head':git('rev-parse','HEAD'),'initial_origin_future_version':'1beb76d3e5f','initial_merge':'fast-forward 3af1e086ad3..1beb76d3e5f','client_pin':git('rev-parse','aee17fea8c4'),'X20_base_path':data['base_path'],'X20_base_path_sha256':data['base_path_sha256'],'sources':sources,'audited_sources':{f:hashlib.sha256((root.parent/'lean/refine'/f).read_bytes()).hexdigest() for f in audited},'cache_reuse':'Fresh-environment rr/objs-x20 overlay already seeded from committed sources; unchanged dependencies reused by reference. Two new modules compiled in dependency order. No retired overlay or object copies. No emitted module consumed.'},indent=2)+'\n')
parts=['# Round 70 complete statements and hypothesis audit\n\n']
parts.append('All statements below are model theorems. No emitted-code refinement, client conformance, conditional Q22 law, probability bound, join or endpoint is established.\n\n')
parts.append('All full statements, including implicit namespace context and explicit Prop premises, follow. accepted_carrier retains exactly round69 accepted_positions premises: honest code, provider, conditional table law, universal first-read budget, reused acceptance, and exclusion of MissingLabelSHA2, Collision and DuplicateHonestLeaf. These are inherited named operational premises and charged events; no new premise is added. Source attachment remains pending. Auxiliary query injectivity is derived from successful strict decoding, not assumed for actual candidates. Generic choice_legal and covered_exact use injectivity, discharged by candidate_transport. Generic pullback and counting statements have no Prop premise. No actual uniformity or historical cap is claimed.\n\n')
for p in sorted((root.parent/'lean/refine').glob('AspisRR70*.lean')):
    parts.append(f'## {p.name}\n\n```lean\n')
    parts.extend(f'{i:4} {line}\n' for i,line in enumerate(p.read_text().splitlines(),1))
    parts.append('```\n\n')
(root/'RR-LEAN-ROUND70-STATEMENTS.md').write_text(''.join(parts))
for a in attempts:
    t=a['receipt']['time.log']
    print(a['attempt'],a.get('source_revision','launcher')[:11],a['exit'],re.search(r'Elapsed .*: (\S+)',t).group(1),re.search(r'Maximum resident set size \(kbytes\): (\d+)',t).group(1),re.search(r'Swaps: (\d+)',t).group(1))
print('FINAL',json.dumps(sources,indent=2))
for s in sources:
    a=next(a for a in attempts if a['attempt']==s['successful_attempt'])
    print('\n'.join(l for l in a['receipt']['stdout.log'].splitlines() if 'depends on axioms' in l))
