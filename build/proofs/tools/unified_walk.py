#!/usr/bin/env python3
"""Unified build: every module of plan.json compiled once, in import order, from src/ into objects/, against the
base library only. A failure is recorded and its dependants are left uncompiled; nothing is repaired.
Resumable from walk.json.

Environment:
  BUILD_DIR       Target build directory containing plan.json and src/ (default: $OFFLOADS/unified-20261126 or cwd)
  BASE_DIR        Prebuilt base directory containing toolchain/, aeneas-direct/, and aeneas/ (default: $OFFLOADS/base-20261125/work2 or $OFFLOADS/base-20261125)
  OFFLOADS        Optional base directory of work areas
  JOBS            Concurrent module compiles, 1..8 (default: MAX_WORKERS or 1)
  TIMEOUT_S       Per-module timeout in seconds (default: 1800)
  DISK_FLOOR_GIB  Stop scheduling new modules if free disk drops below this GiB floor (default: 80)
  TURN_SH         Optional admission script path (default: ~/streamb-slots/turn.sh if present)
  USE_SYSTEMD_SCOPE  Set to 0 to disable systemd-run --user --scope wrapping (default: 1 if available)
"""
import concurrent.futures as cf
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import time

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
JOBS = int(os.environ.get('JOBS', os.environ.get('MAX_WORKERS', '1')))
assert 1 <= JOBS <= 8, f'JOBS must be 1..8 (got {JOBS})'
DISK_FLOOR_GIB = int(os.environ.get('DISK_FLOOR_GIB', '80'))
FLOOR = DISK_FLOOR_GIB * 2**30
LIMIT = os.environ.get('TIMEOUT_S', '1800')
UNIT_PREFIX = os.environ.get('UNIT_PREFIX', 'unified-build')

turn_env = os.environ.get('TURN_SH')
if turn_env:
    TURN_SH = pathlib.Path(turn_env)
else:
    cand_turn = pathlib.Path.home() / 'streamb-slots/turn.sh'
    TURN_SH = cand_turn if cand_turn.is_file() else None
if os.environ.get('USE_TURN_SH', '1') == '0':
    TURN_SH = None

def has_systemd_scope() -> bool:
    if os.environ.get('USE_SYSTEMD_SCOPE', '1') == '0':
        return False
    if not shutil.which('systemd-run'):
        return False
    r = subprocess.run(['systemctl', '--user', 'is-system-running'], capture_output=True, text=True)
    return r.returncode in (0, 1) and r.stdout.strip() in ('running', 'degraded')

USE_SCOPE = has_systemd_scope()
HAS_TIME = pathlib.Path('/usr/bin/time').is_file()
HAS_TIMEOUT = shutil.which('timeout') is not None

plan = json.loads((D / 'plan.json').read_text())
m = plan['modules']
f = D / 'walk.json'
st = json.loads(f.read_text()) if f.exists() else {
    'source_revision': plan['source_revision'],
    'attempts': [],
    'done': [],
    'failed': [],
    'status': 'ready',
    'counter': 0,
}

def save():
    t = f.with_suffix('.tmp')
    t.write_text(json.dumps(st, indent=1))
    t.replace(f)

pk = sorted(p for p in (B / 'aeneas/backends/lean/.lake/packages').glob('*/.lake/build/lib/lean') if p.is_dir())
aeneas_dir = B / 'aeneas-direct' if (B / 'aeneas-direct').is_dir() else B / 'aeneas/backends/lean/.lake/build/lib/lean'
paths = [D / 'objects', aeneas_dir] + pk
env = {k: v for k, v in os.environ.items() if not k.startswith(('ELAN', 'LEAN', 'LAKE'))}
env['LEAN_PATH'] = ':'.join(map(str, paths))
env['STREAMB_CAP_G'] = '8'
env['FV_CAP_G'] = '8'
env['PATH'] = str(B / 'toolchain/bin') + ':' + env.get('PATH', '/usr/bin:/bin')
lean = B / 'toolchain/bin/lean'
src = D / 'src'

def redact(p: pathlib.Path) -> str:
    s = str(p)
    if O is not None:
        s = s.replace(str(O), 'OFFLOADS')
    s = s.replace(str(D), 'BUILD_DIR').replace(str(B), 'BASE_DIR')
    return s

(D / 'ENVIRONMENT.txt').write_text(
    'lean: ' + subprocess.run([str(lean), '--version'], capture_output=True, text=True).stdout.strip()
    + f'\nMAX_WORKERS: {JOBS}\nTIMEOUT_S: {LIMIT}\nDISK_FLOOR_GIB: {DISK_FLOOR_GIB}\n'
    + 'LIMITS: MemoryHigh=6G MemoryMax=8G MemorySwapMax=0 TasksMax=256\n'
    + 'LEAN_PATH:\n' + '\n'.join('  ' + redact(p) for p in paths) + '\n'
)

def one(n, attempt):
    r = m[n]
    source = src / (n.replace('.', '/') + '.lean')
    assert hashlib.sha256(source.read_bytes()).hexdigest() == r['sha256'], n
    out = D / 'objects' / (n.replace('.', '/') + '.olean')
    out.parent.mkdir(parents=True, exist_ok=True)
    free = shutil.disk_usage(D).free
    start = time.monotonic()
    if TURN_SH is not None:
        subprocess.run(['bash', str(TURN_SH)], env=env, check=True)
    cmd = []
    if USE_SCOPE:
        cmd.extend([
            'systemd-run', '--user', '--scope', '-q',
            '--unit', f'{UNIT_PREFIX}-{attempt}',
            '-p', 'MemoryHigh=6G', '-p', 'MemoryMax=8G',
            '-p', 'MemorySwapMax=0', '-p', 'TasksMax=256',
        ])
    if HAS_TIME:
        cmd.extend(['/usr/bin/time', '-v'])
    if HAS_TIMEOUT:
        cmd.extend(['timeout', str(LIMIT)])
    cmd.extend([
        str(lean), '--root=' + str(src), '-j1', '-M7000', '-DElab.async=false',
        *r.get('extra', []), '-o', str(out), str(source),
    ])
    run = subprocess.run(cmd, cwd=src, env=env, capture_output=True, text=True)
    so = run.stdout or ''
    se = run.stderr or ''
    msg = so + '\n' + se
    error = next((x for x in msg.splitlines() if 'error:' in x or 'error(' in x), '')[:400]
    rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', se)
    swap = re.search(r'Swaps:\s*(\d+)', se)
    ok = run.returncode == 0 and out.exists()
    if not ok and out.exists():
        out.unlink()
    if r['group'] == 'audit':
        (D / 'audit').mkdir(exist_ok=True)
        (D / 'audit' / (n + '.out')).write_text(so)
    return {
        'module': n,
        'source_revision': plan['source_revision'],
        'sha256': r['sha256'],
        'exit': run.returncode,
        'ok': ok,
        'wall_seconds': round(time.monotonic() - start, 2),
        'peak_rss_kib': int(rss.group(1)) if rss else None,
        'swap': int(swap.group(1)) if swap else None,
        'error': error.replace(str(D), 'BUILD_DIR').replace(str(B), 'BASE_DIR'),
        'group': r['group'],
        'attempt': attempt,
        'free_bytes': free,
    }

done = set(st['done'])
failed = set(st['failed'])
running = {}
ndep = {n: sum(1 for d in v['deps'] if d not in done) for n, v in m.items()}
rev = {}
for n, v in m.items():
    for d in v['deps']:
        rev.setdefault(d, []).append(n)
ready = sorted(n for n in m if n not in done and n not in failed and ndep[n] == 0)

with cf.ThreadPoolExecutor(JOBS) as ex:
    while True:
        stop = shutil.disk_usage(D).free < FLOOR
        while not stop and ready and len(running) < JOBS:
            n = ready.pop(0)
            st['counter'] += 1
            running[ex.submit(one, n, 'u-%05d' % st['counter'])] = n
        if not running:
            status = 'disk-stop' if stop else ('complete' if len(done) == len(m) else 'complete-with-failures')
            break
        fin, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
        for fu in fin:
            n = running.pop(fu)
            try:
                rec = fu.result()
            except Exception as e:
                rec = {'module': n, 'ok': False, 'exit': -1, 'error': 'walk: ' + repr(e)[:300], 'group': m[n]['group']}
            st['attempts'].append(rec)
            if rec['ok']:
                done.add(n)
                st['done'].append(n)
                for y in rev.get(n, ()):
                    ndep[y] -= 1
                    if ndep[y] == 0 and y not in done and y not in failed:
                        ready.append(y)
                ready.sort()
            else:
                failed.add(n)
                st['failed'].append(n)
                print('FAIL', json.dumps(rec), flush=True)
            st['status'] = 'running'
            save()
            if len(st['attempts']) % 100 == 0:
                print(time.strftime('%H:%M:%S'), 'done', len(done), 'failed', len(failed), 'of', len(m), flush=True)

blocked = sorted(n for n in m if n not in done and n not in failed)
st.update(status=status, blocked=blocked, free_bytes_end=shutil.disk_usage(D).free)
save()
print('summary', status, 'done', len(done), 'failed', len(failed), 'blocked', len(blocked), 'of', len(m), flush=True)
