"""Collect existing round-115 receipts; never launches a compile."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
DEST = Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
ATTEMPTS = [
    ('rr-r115-gate-1', 'AspisRR115OriginGate', '3523d062922'),
    ('rr-r115-gate-2', 'AspisRR115OriginGate', 'dda0ec7f0bb'),
    ('rr-r115-inclusion-1', 'AspisRR115Inclusion', 'dda0ec7f0bb'),
    ('rr-r115-freshness-1', 'AspisRR115FreshnessAudit', '66f4ae35e05'),
    ('rr-r115-freshness-2', 'AspisRR115FreshnessAudit', 'b2fe5c1ab2a'),
    ('rr-r115-freshness-3', 'AspisRR115FreshnessAudit', '1bab43e6d16'),
    ('rr-r115-freshness-4', 'AspisRR115FreshnessAudit', '22c89e17f0d'),
    ('rr-r115-freshness-5', 'AspisRR115FreshnessAudit', 'efc41e35211'),
]
remote = '''import json
from pathlib import Path
W=Path(%r)
print(json.dumps({name:{p.name:p.read_text() for p in (W/'receipts'/name).iterdir() if p.is_file()} for name in %r}))
''' % (W, [a[0] for a in ATTEMPTS])
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, capture_output=True, text=True, check=True)
receipts = json.loads(r.stdout)
result = {'initial_head': 'b7d3461b195', 'initial_merge': 'fetch/merge exit0; fast-forward b7d3461b195 to 85bc6b4125c before edits',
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
(DEST/'RR-LEAN-ROUND115-RECEIPTS.json').write_text(json.dumps(result, indent=2)+'\n')
print('\n'.join(f"{e['attempt']}: exit{e['exit']}, wall{e['wall']}, RSS{e['peak_RSS_KiB']}KiB, swaps{e['swaps']}" for e in result['attempts']))
# Full statements, definitions and proofs; no abbreviated theorem interfaces.
lines = ['# Round 115 complete line-numbered sources\n\nAll results are conditional authored operational-model mathematics.\n']
for p in sorted((DEST.parent/'lean/refine').glob('AspisRR115*.lean')):
    lines += ['\n## '+p.name+'\n\n```lean\n', ''.join(f'{i:4}: {line}'.rstrip()+'\n' for i,line in enumerate(p.read_text().splitlines(),1)), '```\n']
(DEST/'RR-LEAN-ROUND115-STATEMENTS.md').write_text(''.join(lines))
