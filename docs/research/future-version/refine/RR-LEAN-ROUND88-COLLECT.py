#!/usr/bin/env python3
"""Read the round-88 receipt; never launch a compile."""
import subprocess,json,hashlib,re,shlex
from pathlib import Path
OUT=Path(__file__).resolve().parent
W='/home/dombarker/project-offloads/future-version-20261111'
HOST='dombarker@100.108.41.90'
module='AspisRR88SubtreeObstruction'
attempt='rr-r88-subtree-1'
revision=subprocess.check_output(['git','rev-parse','d3a0c7aa807'],text=True).strip()
source=Path('docs/research/future-version/lean/refine/'+module+'.lean')
data=source.read_bytes()
assert data==subprocess.check_output(['git','show',revision+':'+str(source)])
digest=hashlib.sha256(data).hexdigest()
remote="import pathlib,json; p=pathlib.Path("+repr(W+'/receipts/'+attempt)+"); print(json.dumps({f.name:f.read_text() for f in p.iterdir() if f.is_file()}))"
receipt=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes',HOST,'python3 -c '+shlex.quote(remote)],text=True))
log=receipt['stdout.log']; tm=receipt['time.log']
assert digest in log
assert 'sorryAx' not in log
entry=dict(attempt=attempt,target=module+'.lean',source_revision=revision,source_sha256=digest,
 command=f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {module} 63PLACEHOLDER',
 revision_label_correction='The launch accidentally passed 63PLACEHOLDER as its display-only revision label. SHA256 in stdout matches committed d3a0c7aa807 exactly; source_revision above is the verified revision. No source or compilation was changed to repair this metadata.',
 exit=int(receipt['exit'].strip()),wall=re.search(r'Elapsed \(wall clock\) time.*?: (.*)',tm).group(1),
 peak_rss_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',tm).group(1)),swap=int(re.search(r'Swaps: (\d+)',tm).group(1)),
 LEAN_PATH=re.search(r'LEAN_PATH=(.*)',log).group(1),HOLD='Absent before launch and checked again by wrapper',receipts=receipt)
assert entry['exit']==0
(OUT/'RR-LEAN-ROUND88-COMPILES.json').write_text(json.dumps(dict(attempts=[entry],final={module:dict(sha256=digest,successful_attempt=attempt)},scope='Structural diagnostic only; requested core and Round62 rework NOT established'),indent=2)+'\n')
(OUT/'RR-LEAN-ROUND88-STATEMENTS.md').write_text('# Round 88 full structural diagnostic statements and proofs\n\nNo accepted-experiment theorem is claimed.\n\nSHA256 '+digest+'\n\n```lean\n'+'\n'.join(f'{i}: {line}' for i,line in enumerate(data.decode().splitlines(),1))+'\n```\n')
prior=json.loads((OUT/'RR-LEAN-ROUND87-INPUTS.json').read_text())
pin=prior['client_pin']
for item in prior['sources']:
 actual=subprocess.check_output(['git','show',pin+':'+item['path']])
 assert hashlib.sha256(actual).hexdigest()==item['sha256']
model={}
for name in ['AspisRR50TreeCoverage','AspisRR51HistoricalPath','AspisRR67DuplicateHonestLeaf','AspisRR84HonestRunsClassified','AspisRR86CompletedRoots','AspisRR87JointWitness']:
 path=source.parent/(name+'.lean')
 model[str(path)]=hashlib.sha256(path.read_bytes()).hexdigest()
(OUT/'RR-LEAN-ROUND88-INPUTS.json').write_text(json.dumps(dict(client_pin=pin,sources=prior['sources'],model=model,
 initial_merge=dict(before='1576e6fd504',origin_future_version='619216aad9c',exit=0,kind='fast-forward'),
 concurrent_preserved_commit='fe1a434d02cff5220b1e3bd56cab8c965110ce69 (endpoint height-18 precondition; appeared after initial merge)',
 scope='Model structural diagnostic. No emission imported or used; emitted-code hashes and compiled artifacts not claimed as freshly checked.'),indent=2)+'\n')
print(json.dumps({k:v for k,v in entry.items() if k not in ['receipts','LEAN_PATH']},indent=2))
