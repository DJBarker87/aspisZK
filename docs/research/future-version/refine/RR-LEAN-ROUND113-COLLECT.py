"""Collect existing round-113 receipts; never launches a compile."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
DEST = Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
ATTEMPTS = [
    ('rr-r113-receipt-1', 'AspisRR113ChainReceipt', '744b709eb4a'),
    ('rr-r113-receipt-2', 'AspisRR113ChainReceipt', '083871599bb'),
    ('rr-r113-event-1', 'AspisRR113ChronologicalEvent', '0bf7b6025af'),
    ('rr-r113-inclusion-1', 'AspisRR113Inclusion', '22c76cd9819'),
    ('rr-r113-inclusion-2', 'AspisRR113Inclusion', '5bbb1481dea'),
]
remote = '''import json
from pathlib import Path
W=Path(%r)
print(json.dumps({name:{p.name:p.read_text() for p in (W/'receipts'/name).iterdir() if p.is_file()} for name in %r}))
''' % (W, [a[0] for a in ATTEMPTS])
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, capture_output=True, text=True, check=True)
receipts = json.loads(r.stdout)
result = {'initial_head': '3b0265497a95c0a532af7d45fc9271c72819028a', 'initial_merge': 'fetch/merge exit0; already up to date at origin/future-version 7bc5baccfd60c8b310558d2b952a251f278c83ce before edits',
          'client_pin': 'aee17fea8c4c1a015fe04de70cef1a283be2519e', 'attempts': []}
for attempt, target, rev in ATTEMPTS:
    receipt = receipts[attempt]
    revision = subprocess.check_output(['git', 'rev-parse', rev], text=True).strip()
    path = 'docs/research/future-version/lean/refine/' + target + '.lean'
    data = subprocess.check_output(['git', 'show', revision+':'+path])
    sha = hashlib.sha256(data).hexdigest()
    assert sha in receipt['stdout.log']
    time = receipt['time.log']
    label = rev
    entry = {'attempt': attempt, 'target': target, 'source_revision': revision,
             'source_sha256': sha, 'exit': int(receipt['exit'].strip()),
             'command': f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {target} {label}',
             'receipt_directory': f'{W}/receipts/{attempt}', 'receipt': receipt,
             'LEAN_PATH': re.search(r'LEAN_PATH=(.*)', receipt['stdout.log']).group(1),
             'wall': re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)', time).group(1),
             'peak_RSS_KiB': re.search(r'Maximum resident set size \(kbytes\): (\d+)', time).group(1),
             'swaps': re.search(r'Swaps: (\d+)', time).group(1)}
    result['attempts'].append(entry)
(DEST/'RR-LEAN-ROUND113-RECEIPTS.json').write_text(json.dumps(result, indent=2)+'\n')
print('\n'.join(f"{e['attempt']}: exit{e['exit']}, wall{e['wall']}, RSS{e['peak_RSS_KiB']}KiB, swaps{e['swaps']}" for e in result['attempts']))
# Full statements, definitions and proofs; no abbreviated theorem interfaces.
lines = ['# Round 113 complete line-numbered sources\n\nAll results are conditional authored operational-model mathematics.\n']
for p in sorted((DEST.parent/'lean/refine').glob('AspisRR113*.lean')):
    lines += ['\n## '+p.name+'\n\n```lean\n', ''.join(f'{i:4}: {line}'.rstrip()+'\n' for i,line in enumerate(p.read_text().splitlines(),1)), '```\n']
(DEST/'RR-LEAN-ROUND113-STATEMENTS.md').write_text(''.join(lines))
