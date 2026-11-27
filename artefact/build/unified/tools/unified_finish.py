import json, pathlib, os, subprocess, re, hashlib, collections
O = pathlib.Path(os.environ['OFFLOADS']); D = O / 'unified-20261126'; W = O / 'future-version-20261111'; B = O / 'base-20261125/work2'
s = json.load(open(D / 'walk.json')); m = json.load(open(D / 'plan.final-5a268b6e775.json'))['modules']
assert set(s['done']) == set(m) and not s['failed'], 'build incomplete'
last = {}
for a in s['attempts']: last[a['module']] = a
with open(D / 'LEDGER.tsv', 'w') as f:
    f.write('module\tgroup\tsource_sha256\texit\twall_seconds\tpeak_rss_kib\tswaps\tattempt\n')
    for n in sorted(m):
        a = last[n]; assert a['ok'] and a['sha256'] == m[n]['sha256'], n
        f.write('\t'.join(str(x) for x in (n, m[n]['group'], a['sha256'], a['exit'], a['wall_seconds'], a['peak_rss_kib'], a['swap'], a['attempt'])) + '\n')
with open(D / 'ATTEMPTS-NOT-OK.tsv', 'w') as f:
    f.write('module\texit\tattempt\tfirst error\n')
    for a in s['attempts']:
        if not a['ok']: f.write('\t'.join(str(x) for x in (a['module'], a['exit'], a.get('attempt'), (a.get('error') or '').replace('\t', ' '))) + '\n')
objs = sorted(p for p in (D / 'objects').rglob('*.olean'))
with open(D / 'OBJECTS.sha256', 'w') as f:
    for p in objs: f.write(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' + str(p.relative_to(D / 'objects')) + '\n')
pk = sorted(p for p in (B / 'aeneas/backends/lean/.lake/packages').glob('*/.lake/build/lib/lean') if p.is_dir())
env = {k: v for k, v in os.environ.items() if not k.startswith(('ELAN', 'LEAN', 'LAKE'))}
env['LEAN_PATH'] = ':'.join(map(str, [D / 'objects', B / 'aeneas-direct'] + pk)); env['FV_CAP_G'] = '8'
A = D / 'audit'; names = ['PTOP.ComposeReplayX.compose_finalW_self_check_zero_witness', 'PTOP.ComposeCheckZero.exists_nondegenerate_validCov_unbalanced']
(A / 'EpschkAudit.lean').write_text('import ComposeCheckZeroNonzero\nimport ComposeCheckZeroWitnessFinal\n' + ''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
att = 'uni1-epschk-audit-1'
r = subprocess.run(['bash', str(W / 'fv_slot.sh'), att, '600', str(B / 'toolchain/bin/lean'), '-j1', '-M7000', '-DElab.async=false', 'EpschkAudit.lean'], cwd=A, env=env, capture_output=True, text=True)
out = (W / 'receipts' / att / 'stdout.log').read_text(); (A / 'EpschkAudit.out').write_text(out)
tm = (W / 'receipts' / att / 'time.log').read_text()
print('epschk audit exit', r.returncode, re.findall(r'Elapsed[^\n]*|Maximum resident[^\n]*|Swaps[^\n]*', tm)); print(out[-420:])
la = list(last.values())
print('modules', len(m), '| object files (.olean)', len(objs), '| summed wall of final attempts s', round(sum(a['wall_seconds'] for a in la)), '| all attempts', len(s['attempts']), 'summed wall', round(sum(a.get('wall_seconds') or 0 for a in s['attempts'])), '| max rss', max(a['peak_rss_kib'] for a in la), '| swaps', sum(a['swap'] or 0 for a in la), '| slowest', max((a['wall_seconds'], a['module']) for a in la))
print('previous plans:', s.get('previous_plans'))
