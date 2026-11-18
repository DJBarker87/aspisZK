"""Collect existing round-117 receipts; never launches a compile."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
DEST = Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
ATTEMPTS = [('rr-r117-count-1', 'AspisRR117Count', 'cc4fe6dc52d'), ('rr-r117-count-2', 'AspisRR117Count', '911ccfe0c66'), ('rr-r117-count-3', 'AspisRR117Count', 'b1c16dcd1a0'), ('rr-r117-sum-1', 'AspisRR117Sum', '2f7dfeb574d'), ('rr-r117-sum-2', 'AspisRR117Sum', 'd6b2b031aeb'), ('rr-r117-sum-3', 'AspisRR117Sum', 'eac0eb45326'), ('rr-r117-sum-4', 'AspisRR117Sum', 'ccb8995b48e'), ('rr-r117-sum-5', 'AspisRR117Sum', '44043449461'), ('rr-r117-sum-6', 'AspisRR117Sum', '6f5b9b881c0'), ('rr-r117-accepted-1', 'AspisRR117AcceptedSum', '6f5b9b881c0'), ('rr-r117-accepted-2', 'AspisRR117AcceptedSum', 'd7243dbb851'), ('rr-r117-accepted-3', 'AspisRR117AcceptedSum', '0d6178f13ef')]
remote = '''import json
from pathlib import Path
W=Path(%r)
print(json.dumps({name:{p.name:p.read_text() for p in (W/'receipts'/name).iterdir() if p.is_file()} for name in %r}))
''' % (W, [a[0] for a in ATTEMPTS])
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, capture_output=True, text=True, check=True)
receipts = json.loads(r.stdout)
result = {'initial_head': 'b53b36066b6', 'initial_merge': 'fetch/merge exit0; fast-forward b53b36066b6 to fbeebec0517 before edits',
          'client_pin': 'aee17fea8c4c1a015fe04de70cef1a283be2519e', 'attempts': []}
for attempt, target, rev in ATTEMPTS:
    receipt = receipts[attempt]
    revision = subprocess.check_output(['git', 'rev-parse', rev], text=True).strip()
    path = 'docs/research/future-version/lean/refine/' + target + '.lean'
    data = subprocess.check_output(['git', 'show', revision+':'+path])
    sha = hashlib.sha256(data).hexdigest()
    assert sha in receipt['stdout.log']
    time = receipt['time.log']
    label = '438-verify-hash' if attempt == 'rr-r117-count-2' else rev
    entry = {'attempt': attempt, 'target': target, 'source_revision': revision, 'wrapper_revision_label': label,
             'source_sha256': sha, 'exit': int(receipt['exit'].strip()),
             'command': f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {target} {label}',
             'receipt_directory': f'{W}/receipts/{attempt}', 'receipt': receipt,
             'LEAN_PATH': re.search(r'LEAN_PATH=(.*)', receipt['stdout.log']).group(1),
             'wall': re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)', time).group(1),
             'peak_RSS_KiB': re.search(r'Maximum resident set size \(kbytes\): (\d+)', time).group(1),
             'swaps': re.search(r'Swaps: (\d+)', time).group(1)}
    result['attempts'].append(entry)
(DEST/'RR-LEAN-ROUND117-RECEIPTS.json').write_text(json.dumps(result, indent=2)+'\n')
print('\n'.join(f"{e['attempt']}: exit{e['exit']}, wall{e['wall']}, RSS{e['peak_RSS_KiB']}KiB, swaps{e['swaps']}" for e in result['attempts']))
# Full statements, definitions and proofs; no abbreviated theorem interfaces.
lines = ['# Round 117 complete line-numbered sources\n\nAll results are conditional authored operational-model mathematics.\n']
for p in sorted((DEST.parent/'lean/refine').glob('AspisRR117*.lean')):
    lines += ['\n## '+p.name+'\n\n```lean\n', ''.join(f'{i:4}: {line}'.rstrip()+'\n' for i,line in enumerate(p.read_text().splitlines(),1)), '```\n']
(DEST/'RR-LEAN-ROUND117-STATEMENTS.md').write_text(''.join(lines))
