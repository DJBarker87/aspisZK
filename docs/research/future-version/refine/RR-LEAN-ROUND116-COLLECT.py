"""Collect existing round-116 receipts; never launches a compile."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
DEST = Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
ATTEMPTS = [('rr-r116-earliest-1', 'AspisRR116EarliestEligible', '8aeb5ec8813'), ('rr-r116-earliest-2', 'AspisRR116EarliestEligible', '9ad5864cd51'), ('rr-r116-prediction-1', 'AspisRR116Prediction', '9ad5864cd51'), ('rr-r116-prediction-2', 'AspisRR116Prediction', '69b5cd24319'), ('rr-r116-inclusion-1', 'AspisRR116Inclusion', '57fd8f60562'), ('rr-r116-cached-1', 'AspisRR116CachedScanner', '174baa4ee6f'), ('rr-r116-prefix-1', 'AspisRR116PrefixScanner', '34d19637dfa'), ('rr-r116-prefix-2', 'AspisRR116PrefixScanner', '618b9273949'), ('rr-r116-indexed-1', 'AspisRR116IndexedScanner', '618b9273949'), ('rr-r116-indexed-2', 'AspisRR116IndexedScanner', '5842a415c39'), ('rr-r116-indexed-3', 'AspisRR116IndexedScanner', 'c1be82a80aa'), ('rr-r116-indexed-4', 'AspisRR116IndexedScanner', 'bf01432bf8c'), ('rr-r116-indexed-5', 'AspisRR116IndexedScanner', 'a9f61d10a6f'), ('rr-r116-observer-1', 'AspisRR116IndexedEvent', 'ef27b0fcf46'), ('rr-r116-observer-2', 'AspisRR116IndexedEvent', '5295232806f'), ('rr-r116-product-1', 'AspisRR116ProductBound', '766265ad75d'), ('rr-r116-product-2', 'AspisRR116ProductBound', '20d9e1b4e97'), ('rr-r116-product-3', 'AspisRR116ProductBound', '990fa7d551c'), ('rr-r116-product-4', 'AspisRR116ProductBound', 'f09fc61ee4a'), ('rr-r116-product-5', 'AspisRR116ProductBound', '713ae493f89'), ('rr-r116-product-6', 'AspisRR116ProductBound', 'aec22f64894'), ('rr-r116-operational-1', 'AspisRR116OperationalBound', '066e0487ab9'), ('rr-r116-unique-1', 'AspisRR116ChainUniqueness', 'fc4249d1307')]
remote = '''import json
from pathlib import Path
W=Path(%r)
print(json.dumps({name:{p.name:p.read_text() for p in (W/'receipts'/name).iterdir() if p.is_file()} for name in %r}))
''' % (W, [a[0] for a in ATTEMPTS])
r = subprocess.run(['ssh', '-o', 'BatchMode=yes', 'dombarker@100.108.41.90', 'python3 -'], input=remote, capture_output=True, text=True, check=True)
receipts = json.loads(r.stdout)
result = {'initial_head': '9cab30fb26d', 'initial_merge': 'fetch/merge exit0; fast-forward 9cab30fb26d to e8b866b625f before edits',
          'client_pin': 'aee17fea8c4c1a015fe04de70cef1a283be2519e', 'attempts': []}
for attempt, target, rev in ATTEMPTS:
    receipt = receipts[attempt]
    revision = subprocess.check_output(['git', 'rev-parse', rev], text=True).strip()
    path = 'docs/research/future-version/lean/refine/' + target + '.lean'
    data = subprocess.check_output(['git', 'show', revision+':'+path])
    sha = hashlib.sha256(data).hexdigest()
    assert sha in receipt['stdout.log']
    time = receipt['time.log']
    label = {'rr-r116-inclusion-1':'HEAD-66','rr-r116-prefix-1':'d787'}.get(attempt, rev)
    entry = {'attempt': attempt, 'target': target, 'source_revision': revision, 'wrapper_revision_label': label,
             'source_sha256': sha, 'exit': int(receipt['exit'].strip()),
             'command': f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {target} {label}',
             'receipt_directory': f'{W}/receipts/{attempt}', 'receipt': receipt,
             'LEAN_PATH': re.search(r'LEAN_PATH=(.*)', receipt['stdout.log']).group(1),
             'wall': re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)', time).group(1),
             'peak_RSS_KiB': re.search(r'Maximum resident set size \(kbytes\): (\d+)', time).group(1),
             'swaps': re.search(r'Swaps: (\d+)', time).group(1)}
    result['attempts'].append(entry)
(DEST/'RR-LEAN-ROUND116-RECEIPTS.json').write_text(json.dumps(result, indent=2)+'\n')
print('\n'.join(f"{e['attempt']}: exit{e['exit']}, wall{e['wall']}, RSS{e['peak_RSS_KiB']}KiB, swaps{e['swaps']}" for e in result['attempts']))
# Full statements, definitions and proofs; no abbreviated theorem interfaces.
lines = ['# Round 116 complete line-numbered sources\n\nAll results are conditional authored operational-model mathematics.\n']
for p in sorted((DEST.parent/'lean/refine').glob('AspisRR116*.lean')):
    lines += ['\n## '+p.name+'\n\n```lean\n', ''.join(f'{i:4}: {line}'.rstrip()+'\n' for i,line in enumerate(p.read_text().splitlines(),1)), '```\n']
(DEST/'RR-LEAN-ROUND116-STATEMENTS.md').write_text(''.join(lines))
