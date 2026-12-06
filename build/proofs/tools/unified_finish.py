#!/usr/bin/env python3
"""Write LEDGER.tsv, ATTEMPTS-NOT-OK.tsv, and OBJECTS.sha256 from walk.json and plan.json,
and run the EpschkAudit check if its dependencies compiled.
"""
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess

O = pathlib.Path(os.environ['OFFLOADS']) if os.environ.get('OFFLOADS') else None
if os.environ.get('BUILD_DIR'):
    D = pathlib.Path(os.environ['BUILD_DIR'])
elif O is not None:
    D = O / 'unified-20261126'
else:
    D = pathlib.Path.cwd()

def resolve_base_dir() -> pathlib.Path:
    if os.environ.get('BASE_DIR'):
        return pathlib.Path(os.environ['BASE_DIR'])
    if O is not None:
        for cand in (O / 'base-20261125/work2', O / 'base-20261125'):
            if (cand / 'toolchain/bin/lean').is_file():
                return cand
    raise SystemExit('Set BASE_DIR to the prebuilt base directory (containing toolchain/ and aeneas-direct/)')

B = resolve_base_dir()
s = json.loads((D / 'walk.json').read_text())
m = json.loads((D / 'plan.json').read_text())['modules']
done = set(s['done'])
failed = set(s['failed'])
blocked = sorted(n for n in m if n not in done and n not in failed)

last = {}
for a in s['attempts']:
    last[a['module']] = a

with open(D / 'LEDGER.tsv', 'w') as f:
    f.write('module\tgroup\tsource_sha256\texit\twall_seconds\tpeak_rss_kib\tswaps\tattempt\n')
    for n in sorted(done):
        a = last[n]
        assert a['ok'] and a['sha256'] == m[n]['sha256'], n
        f.write('\t'.join(str(x) for x in (
            n, m[n]['group'], a['sha256'], a['exit'], a['wall_seconds'],
            a['peak_rss_kib'], a['swap'], a['attempt'],
        )) + '\n')

with open(D / 'ATTEMPTS-NOT-OK.tsv', 'w') as f:
    f.write('module\texit\tattempt\tfirst error\n')
    for a in s['attempts']:
        if not a['ok']:
            f.write('\t'.join(str(x) for x in (
                a['module'], a['exit'], a.get('attempt'), (a.get('error') or '').replace('\t', ' '),
            )) + '\n')

objs = sorted(p for p in (D / 'objects').rglob('*.olean'))
with open(D / 'OBJECTS.sha256', 'w') as f:
    for p in objs:
        f.write(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' + str(p.relative_to(D / 'objects')) + '\n')

pk = sorted(p for p in (B / 'aeneas/backends/lean/.lake/packages').glob('*/.lake/build/lib/lean') if p.is_dir())
aeneas_dir = B / 'aeneas-direct' if (B / 'aeneas-direct').is_dir() else B / 'aeneas/backends/lean/.lake/build/lib/lean'
env = {k: v for k, v in os.environ.items() if not k.startswith(('ELAN', 'LEAN', 'LAKE'))}
env['LEAN_PATH'] = ':'.join(map(str, [D / 'objects', aeneas_dir] + pk))
env['STREAMB_CAP_G'] = '8'
env['FV_CAP_G'] = '8'

eps_deps = ('ComposeCheckZeroNonzero', 'ComposeCheckZeroWitnessFinal')
if all(d in done for d in eps_deps):
    A = D / 'audit'
    A.mkdir(exist_ok=True)
    names = [
        'PTOP.ComposeReplayX.compose_finalW_self_check_zero_witness',
        'PTOP.ComposeCheckZero.exists_nondegenerate_validCov_unbalanced',
    ]
    (A / 'EpschkAudit.lean').write_text(
        'import ComposeCheckZeroNonzero\nimport ComposeCheckZeroWitnessFinal\n'
        + ''.join(f'#check {n}\n#print axioms {n}\n' for n in names)
    )
    turn_sh = pathlib.Path(os.environ['TURN_SH']) if os.environ.get('TURN_SH') else (pathlib.Path.home() / 'streamb-slots/turn.sh')
    if turn_sh.is_file() and os.environ.get('USE_TURN_SH', '1') != '0':
        subprocess.run(['bash', str(turn_sh)], env=env, check=True)
    cmd = []
    if os.environ.get('USE_SYSTEMD_SCOPE', '1') != '0' and shutil.which('systemd-run'):
        sr = subprocess.run(['systemctl', '--user', 'is-system-running'], capture_output=True, text=True)
        if sr.returncode in (0, 1) and sr.stdout.strip() in ('running', 'degraded'):
            cmd.extend([
                'systemd-run', '--user', '--scope', '-q',
                '-p', 'MemoryHigh=6G', '-p', 'MemoryMax=8G',
                '-p', 'MemorySwapMax=0', '-p', 'TasksMax=256',
            ])
    if pathlib.Path('/usr/bin/time').is_file():
        cmd.extend(['/usr/bin/time', '-v'])
    if shutil.which('timeout'):
        cmd.extend(['timeout', os.environ.get('TIMEOUT_S', '1800')])
    cmd.extend([str(B / 'toolchain/bin/lean'), '-j1', '-M7000', '-DElab.async=false', 'EpschkAudit.lean'])
    r = subprocess.run(cmd, cwd=A, env=env, capture_output=True, text=True)
    out = r.stdout or ''
    (A / 'EpschkAudit.out').write_text(out)
    tm = r.stderr or ''
    print('epschk audit exit', r.returncode, re.findall(r'Elapsed[^\n]*|Maximum resident[^\n]*|Swaps[^\n]*', tm))
    print(out[-420:])
else:
    print('epschk audit skipped: missing dependencies', [d for d in eps_deps if d not in done])

la = [last[n] for n in done if n in last]
print(
    'modules', len(m),
    '| done', len(done),
    '| failed', len(failed),
    '| blocked', len(blocked),
    '| object files (.olean)', len(objs),
    '| summed wall of final attempts s', round(sum(a['wall_seconds'] for a in la)),
    '| all attempts', len(s['attempts']),
    'summed wall', round(sum(a.get('wall_seconds') or 0 for a in s['attempts'])),
    '| max rss', max((a['peak_rss_kib'] or 0 for a in la), default=0),
    '| swaps', sum(a.get('swap') or 0 for a in la),
    '| slowest', max(((a['wall_seconds'], a['module']) for a in la), default=(0, '')),
)
