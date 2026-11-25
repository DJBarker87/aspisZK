#!/usr/bin/env python3
"""Status: target not yet established. Summarize recorded evidence, never execute gates."""
import hashlib, json, pathlib, re, subprocess

base = pathlib.Path(__file__).resolve().parent
repo = base.parents[2]
old = json.loads((base / 'attempts.json').read_text())
notes = {r['attempt']: r['note'] for r in old['attempts']}
notes['WALLET2-export-43'] = 'Driver invocation passed timeout twice; exit125 before audit. Corrected command44.'
notes['WALLET2-export-44'] = 'Offline export confidentiality audit; no proving, RPC or funding.'
rows = []
for directory in sorted((base / 'receipts').iterdir(), key=lambda d: int(d.name.rsplit('-', 1)[1])):
    def read(name):
        p = directory / name
        return p.read_text().strip() if p.exists() else ''
    times = read('scope_wall').split()
    swap = re.search(r'Swaps: (\d+)', read('time.log'))
    rows.append(dict(attempt=directory.name, exit=read('exit') or 'running',
                     scope_seconds=float(times[1])-float(times[0]) if len(times) == 2 else None,
                     cgroup_peak_bytes=int(read('cgroup_memory_peak')) if read('cgroup_memory_peak') else None,
                     swaps=int(swap[1]) if swap else None, limits=read('limits.txt'),
                     note=notes.get(directory.name, 'See receipt.')))
(base / 'attempts.json').write_text(json.dumps(dict(status='target not yet established', attempts=rows), indent=2)+'\n')
lines = ['# WALLET-2 attempt ledger', '', 'Status: target not yet established.', '',
         'Original commands, admission reservations, caps, limits, GNU time, exits,',
         'stdout/stderr and memory events are retained in `receipts/NAME/`.',
         '`scope_wall` records UTC epoch start/end; cgroup peaks include descendants.',
         'No swap was allowed. Development failures are not release passes.',
         'Historical intermediate development trees were not all committed. Their',
         'exact full-source revisions cannot be reconstructed from the branch alone.',
         'Mutation source/plant hashes are recorded separately. Final native-test',
         'source is ff5d55f6979 plus the paired-example import fix; exact final files',
         'are in SOURCE-MANIFEST.json. No Lean target ran; #print axioms is N/A.', '',
         '| Attempt | Exit | Scope seconds | Cgroup peak MiB | Swap | Result / correction |',
         '| --- | ---: | ---: | ---: | --- | --- |']
for row in rows:
    seconds = f"{row['scope_seconds']:.3f}" if row['scope_seconds'] is not None else 'pending'
    peak = f"{row['cgroup_peak_bytes']/1048576:.1f}" if row['cgroup_peak_bytes'] is not None else 'pending'
    lines.append(f"| {row['attempt']} | {row['exit']} | {seconds} | {peak} | {row['swaps']} | {row['note']} |")
lines += ['', 'Attempt36 was not launched: its chain stopped on35. All actual names are',
          'within the80-attempt budget. No OOM-killed job was rerun with a larger cap.',
          'The proof scope has a progress/resource review in',
          '`public/size-resource-review.json.log`. The four pin ELFs were not rebuilt.',
          'Only the separately identified ancillary SPL noop was built.']
(base / 'ATTEMPTS.md').write_text('\n'.join(lines)+'\n')

size = base / 'public/size-result.json'
if size.exists():
    record = json.loads(size.read_text())
    lines = ['# WALLET-2 paired timing results', '', 'Status: target not yet established.', '',
             'G-SIZE fails the individual-pair +10% reading. No pair was discarded.',
             'All 20 prescribed calls ran in release on the same admitted fv_slot host',
             'scope, with fresh OS randomness and one per-device ledger. Inputs are',
             'identical semantic request/witness/compiled snapshot within each pair;',
             'nonce/entropy draws deliberately differ. No funding/broadcast occurred.',
             'Compilation and input acquisition are outside both clocks. Wallet time',
             'includes wrapper checks, key generation and durable retention; direct',
             'time surrounds the unchanged OS publication entry. CPU tick deltas and',
             'attempt counts remain in public/size-result.json (CLK_TCK recorded).', '',
             '| Spend | Round/order | Wallet seconds | Direct seconds | Wallet/direct | +10% |',
             '| --- | --- | ---: | ---: | ---: | --- |']
    for row in record['pairs']:
        lines.append(f"| {row['kind']} | {row['round']}/{row['order']} | {row['wallet']['wall_seconds']:.6f} | {row['direct']['wall_seconds']:.6f} | {row['ratio']:.6f} | {'PASS' if row['within_10_percent'] else 'FAIL'} |")
    lines += ['', '| Spend | Wallet total seconds | Direct total seconds | Aggregate ratio | Every pair passes |',
              '| --- | ---: | ---: | ---: | --- |']
    for row in record['summaries']:
        lines.append(f"| {row['kind']} | {row['wallet_total_seconds']:.6f} | {row['direct_total_seconds']:.6f} | {row['aggregate_ratio']:.6f} | {row['every_individual_pair_within_10_percent']} |")
    lines += ['', 'An aggregate diagnostic is not a universal/per-call bound and cannot erase',
              'individual failures. The original pilot measurements below are retained,',
              'rounded to the precision actually preserved in their stdout records:', '',
              '| Attempt/spend | Wallet seconds | Direct seconds | Ratio |',
              '| --- | ---: | ---: | ---: |']
    for attempt, kind, wallet, direct in [(27,'transfer',48.193,53.685),(29,'transfer',55.621,49.659),(31,'transfer',50.423,51.263),(33,'transfer',50.385,50.183),(33,'withdrawal',48.718,45.407)]:
        lines.append(f'| {attempt}/{kind} | {wallet:.3f} | {direct:.3f} | {wallet/direct:.6f} |')
    lines += ['', 'The 29 transfer pilot also fails (+12.0%). All pilot calls reserved one',
              'attempt, checked on device. The prespecified extra run addressed this',
              'identified timing variability; it did not authorize changing the gate.',
              'Request/compiled-public hashes are in each row; private witnesses were',
              'not exported. Retained already-spent notes served only as offline timing',
              'witnesses with reconstructed historical membership and an empty local',
              'spent list. No timed proof was submitted or represented as a new spend.',
              'No source change or further unchanged timing replay is proposed here.']
    (base / 'SIZE.md').write_text('\n'.join(lines)+'\n')

files = []
for path in sorted((repo / 'crates/aspis-wallet').rglob('*')):
    if path.is_file() and not any(part in ('target', '__pycache__') for part in path.parts):
        files.append(path)
files += sorted(p for p in base.iterdir() if p.suffix in ('.py', '.sh', '.md'))
manifest = dict(status='target not yet established', pin='ea976ef67b607cd4895de3663cc24d4e05965f87',
                native_test_source_base='ff5d55f69798a6cbb4a29133789c12bfafe49b9d',
                qualification='paired.rs import fix and evidence additions follow base; no source refinement claimed',
                hw_spec_revision='f87bf7fd10b', hw_spec_blob='db55fc8106693a2e929a7b027e91c78de2e1e3e0',
                files={str(p.relative_to(repo)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
protected = ['programs', 'crates/aspis-prover', 'crates/aspis-statement', 'crates/aspis-r1-cost-probe', 'Cargo.toml', 'Cargo.lock']
manifest['protected_source_diff'] = subprocess.check_output(['git','diff',manifest['pin'],'--',*protected], cwd=repo, text=True)
assert not manifest['protected_source_diff']
(base / 'SOURCE-MANIFEST.json').write_text(json.dumps(manifest, indent=2)+'\n')
