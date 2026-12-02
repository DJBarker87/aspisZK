#!/usr/bin/env python3
# Unified build: every module of plan.json compiled once, in import order, from src/ into objects/, against the
# base library only. A failure is recorded and its dependants are left uncompiled; nothing is repaired.
# Resumable from walk.json. Environment: OFFLOADS (base directory of the build host's work areas).
import pathlib, json, os, subprocess, time, hashlib, shutil, re, threading, concurrent.futures as cf
O = pathlib.Path(os.environ['OFFLOADS'])
D = O / 'unified-20261126'; W = O / 'future-version-20261111'; B = O / 'base-20261125/work2'
JOBS = int(os.environ.get('JOBS', '1')); assert JOBS == 1, 'one compile per worker'; FLOOR = 64 * 2**30; LIMIT = '600'
plan = json.loads((D / 'plan.json').read_text()); m = plan['modules']
f = D / 'walk.json'
st = json.loads(f.read_text()) if f.exists() else {'source_revision': plan['source_revision'], 'attempts': [], 'done': [], 'failed': [], 'status': 'ready', 'counter': 0}
def save():
    t = f.with_suffix('.tmp'); t.write_text(json.dumps(st, indent=1)); t.replace(f)
pk = sorted(p for p in (B / 'aeneas/backends/lean/.lake/packages').glob('*/.lake/build/lib/lean') if p.is_dir())
paths = [D / 'objects', B / 'aeneas-direct'] + pk
env = {k: v for k, v in os.environ.items() if not k.startswith(('ELAN', 'LEAN', 'LAKE'))}
env['LEAN_PATH'] = ':'.join(map(str, paths)); env['FV_CAP_G'] = '8'; env['PATH'] = str(B / 'toolchain/bin') + ':' + env['PATH']
lean = B / 'toolchain/bin/lean'; src = D / 'src'
(D / 'ENVIRONMENT.txt').write_text('lean: ' + subprocess.run([str(lean), '--version'], capture_output=True, text=True).stdout.strip() + '\nLEAN_PATH:\n' + '\n'.join('  ' + str(p).replace(str(O), 'OFFLOADS') for p in paths) + '\n')
def one(n, attempt):
    r = m[n]; source = src / (n.replace('.', '/') + '.lean')
    assert hashlib.sha256(source.read_bytes()).hexdigest() == r['sha256'], n
    out = D / 'objects' / (n.replace('.', '/') + '.olean'); out.parent.mkdir(parents=True, exist_ok=True)
    free = shutil.disk_usage(D).free; start = time.monotonic()
    subprocess.run(['bash', str(pathlib.Path.home() / 'streamb-slots/turn.sh')], env=env, check=True)
    run = subprocess.run(['bash', str(W / 'fv_slot.sh'), attempt, LIMIT, str(lean), '--root=' + str(src), '-j1', '-M7000', '-DElab.async=false', *r.get('extra', []), '-o', str(out), str(source)], cwd=src, env=env, capture_output=True, text=True)
    receipt = W / 'receipts' / attempt
    def rd(x):
        p = receipt / x; return p.read_text(errors='replace') if p.exists() else ''
    so = rd('stdout.log'); msg = so + '\n' + rd('stderr.log') + '\n' + (run.stdout or '') + '\n' + (run.stderr or '')
    error = next((x for x in msg.splitlines() if 'error:' in x or 'error(' in x), '')[:400]
    tm = rd('time.log'); rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', tm); swap = re.search(r'Swaps:\s*(\d+)', tm)
    ok = run.returncode == 0 and out.exists()
    if not ok and out.exists(): out.unlink()
    if r['group'] == 'audit' or n == 'FundAxiomsV10':
        (D / 'audit').mkdir(exist_ok=True); (D / 'audit' / (n + '.out')).write_text(so)
    return {'module': n, 'source_revision': plan['source_revision'], 'sha256': r['sha256'], 'exit': run.returncode, 'ok': ok, 'wall_seconds': round(time.monotonic() - start, 2), 'peak_rss_kib': int(rss.group(1)) if rss else None, 'swap': int(swap.group(1)) if swap else None, 'error': error.replace(str(O), 'OFFLOADS'), 'group': r['group'], 'attempt': attempt, 'free_bytes': free}
done = set(st['done']); failed = set(st['failed']); running = {}
ndep = {n: sum(1 for d in v['deps'] if d not in done) for n, v in m.items()}
rev = {}
for n, v in m.items():
    for d in v['deps']: rev.setdefault(d, []).append(n)
ready = sorted(n for n in m if n not in done and n not in failed and ndep[n] == 0)
with cf.ThreadPoolExecutor(JOBS) as ex:
    while True:
        stop = shutil.disk_usage(D).free < FLOOR
        while not stop and ready and len(running) < JOBS:
            n = ready.pop(0); st['counter'] += 1
            running[ex.submit(one, n, 'l1-20261202-%05d' % st['counter'])] = n
        if not running:
            status = 'disk-stop' if stop else ('complete' if len(done) == len(m) else 'complete-with-failures'); break
        fin, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
        for fu in fin:
            n = running.pop(fu)
            try: rec = fu.result()
            except Exception as e: rec = {'module': n, 'ok': False, 'exit': -1, 'error': 'walk: ' + repr(e)[:300], 'group': m[n]['group']}
            st['attempts'].append(rec)
            if rec['ok']:
                done.add(n); st['done'].append(n)
                for y in rev.get(n, ()):
                    ndep[y] -= 1
                    if ndep[y] == 0 and y not in done and y not in failed: ready.append(y)
                ready.sort()
            else: failed.add(n); st['failed'].append(n); print('FAIL', json.dumps(rec), flush=True)
            st['status'] = 'running'
            save()
            if len(st['attempts']) % 100 == 0: print(time.strftime('%H:%M:%S'), 'done', len(done), 'failed', len(failed), 'of', len(m), flush=True)
blocked = sorted(n for n in m if n not in done and n not in failed)
st.update(status=status, blocked=blocked, free_bytes_end=shutil.disk_usage(D).free); save()
print('summary', status, 'done', len(done), 'failed', len(failed), 'blocked', len(blocked), 'of', len(m), flush=True)
