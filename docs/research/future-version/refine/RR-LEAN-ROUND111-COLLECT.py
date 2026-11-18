"""Collect existing round-111 receipts; never launches a compile."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
DEST = Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
ATTEMPTS = [
    ('rr-r111-scanner-1', 'AspisRR111Scanner', '0807a2a5150'),
    ('rr-r111-scanner-2', 'AspisRR111Scanner', 'a54edfac28f'),
    ('rr-r111-prefix-1', 'AspisRR111PrefixScanner', 'a54edfac28f'),
    ('rr-r111-candidate-1', 'AspisRR111CandidateScanner', '0a23b7b4a4b'),
    ('rr-r111-index-1', 'AspisRR111IndexedEvent', '0a23b7b4a4b'),
    ('rr-r111-selected-1', 'AspisRR111SelectedScanner', '62038aca3dd'),
    ('rr-r111-inclusion-1', 'AspisRR111Inclusion', '6d5f64bb31b'),
    ('rr-r111-index-2', 'AspisRR111IndexedEvent', 'a137c5dc38c'),
    ('rr-r111-selected-2', 'AspisRR111SelectedScanner', 'a137c5dc38c'),
    ('rr-r111-inclusion-2', 'AspisRR111Inclusion', 'a137c5dc38c'),
]
remote = '''import json
from pathlib import Path
W=Path(%r)
print(json.dumps({name:{p.name:p.read_text() for p in (W/'receipts'/name).iterdir() if p.is_file()} for name in %r}))
''' % (W, [a[0] for a in ATTEMPTS])
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, capture_output=True, text=True, check=True)
receipts = json.loads(r.stdout)
result = {'initial_head': '6d6be1a7711', 'initial_merge': 'fetch/merge exit0; fast-forward to 2ad56fdcd1b before edits',
          'client_pin': 'aee17fea8c4c1a015fe04de70cef1a283be2519e', 'attempts': []}
for attempt, target, rev in ATTEMPTS:
    receipt = receipts[attempt]
    revision = subprocess.check_output(['git', 'rev-parse', rev], text=True).strip()
    path = 'docs/research/future-version/lean/refine/' + target + '.lean'
    data = subprocess.check_output(['git', 'show', revision+':'+path])
    sha = hashlib.sha256(data).hexdigest()
    assert sha in receipt['stdout.log']
    time = receipt['time.log']
    label = 'a0' if attempt == 'rr-r111-index-2' else rev
    entry = {'attempt': attempt, 'target': target, 'source_revision': revision,
             'source_sha256': sha, 'exit': int(receipt['exit'].strip()),
             'command': f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {target} {label}',
             'receipt_directory': f'{W}/receipts/{attempt}', 'receipt': receipt,
             'LEAN_PATH': re.search(r'LEAN_PATH=(.*)', receipt['stdout.log']).group(1),
             'wall': re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)', time).group(1),
             'peak_RSS_KiB': re.search(r'Maximum resident set size \(kbytes\): (\d+)', time).group(1),
             'swaps': re.search(r'Swaps: (\d+)', time).group(1)}
    if attempt == 'rr-r111-index-2':
        entry['revision_label_correction'] = 'Raw argv/stdout label a0 was mistyped. Actual source is committed at a137c5dc38c; SHA256 matches git show for that revision. Raw receipt preserved.'
    result['attempts'].append(entry)
(DEST/'RR-LEAN-ROUND111-RECEIPTS.json').write_text(json.dumps(result, indent=2)+'\n')
print('\n'.join(f"{e['attempt']}: exit{e['exit']}, wall{e['wall']}, RSS{e['peak_RSS_KiB']}KiB, swaps{e['swaps']}" for e in result['attempts']))
# Full statements, definitions and proofs; no abbreviated theorem interfaces.
lines = ['# Round 111 complete line-numbered sources\n\nAll results are conditional authored operational-model mathematics.\n']
for p in sorted((DEST.parent/'lean/refine').glob('AspisRR111*.lean')):
    lines += ['\n## '+p.name+'\n\n```lean\n', ''.join(f'{i:4}: {line}'.rstrip()+'\n' for i,line in enumerate(p.read_text().splitlines(),1)), '```\n']
(DEST/'RR-LEAN-ROUND111-STATEMENTS.md').write_text(''.join(lines))
