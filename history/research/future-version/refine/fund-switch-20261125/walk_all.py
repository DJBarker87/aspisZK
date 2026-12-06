#!/usr/bin/env python3
# Compile-only walk: every module of plan.json in import order into a fresh overlay; a failure is recorded and
# its dependants are left uncompiled; nothing is repaired. Resumable from walk-all.json.
import pathlib, json, os, subprocess, time, hashlib, shutil, re, threading, concurrent.futures as cf
D = pathlib.Path(os.environ['OFFLOADS']) / 'fund-switch-20261125'
W = pathlib.Path(os.environ['OFFLOADS']) / 'future-version-20261111'
JOBS = 3; FLOOR = 64 * 2**30; LIMIT = '600'
plan = json.loads((D / 'plan.json').read_text()); m = plan['modules']
f = D / 'walk-all.json'
st = json.loads(f.read_text()) if f.exists() else {'source_revision': plan['source_revision'], 'attempts': [], 'done': [], 'failed': [], 'status': 'ready', 'counter': 0}
lock = threading.Lock()
def save():
    t = f.with_suffix('.tmp'); t.write_text(json.dumps(st, indent=1)); t.replace(f)
paths = [D / 'overlay2'] + [W / x[2:] for x in plan['lean_path'] if x.startswith('W/')]
env = os.environ.copy(); env['LEAN_PATH'] = ':'.join(map(str, paths)); env['FV_CAP_G'] = '8'
lean = pathlib.Path.home() / '.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
def one(n, attempt):
    r = m[n]; source = D / 'sources' / (n.replace('.', '/') + '.lean')
    assert hashlib.sha256(source.read_bytes()).hexdigest() == r['sha256'], n
    out = D / 'overlay2' / (n.replace('.', '/') + '.olean'); out.parent.mkdir(parents=True, exist_ok=True)
    free = shutil.disk_usage(D).free; start = time.monotonic()
    run = subprocess.run(['bash', str(W / 'fv_slot.sh'), attempt, LIMIT, str(lean), '-j1', '-M7000', '-DElab.async=false', '-o', str(out), source.name], cwd=source.parent, env=env, capture_output=True, text=True)
    receipt = W / 'receipts' / attempt
    def rd(x):
        p = receipt / x; return p.read_text(errors='replace') if p.exists() else ''
    msg = rd('stdout.log') + '\n' + rd('stderr.log') + '\n' + (run.stdout or '') + '\n' + (run.stderr or '')
    error = next((x for x in msg.splitlines() if 'error:' in x or 'error(' in x), '')[:400]
    tm = rd('time.log'); rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', tm); swap = re.search(r'Swaps:\s*(\d+)', tm)
    ok = run.returncode == 0 and out.exists()
    if not ok and out.exists(): out.unlink()
    return {'module': n, 'sha256': r['sha256'], 'exit': run.returncode, 'ok': ok, 'wall_seconds': round(time.monotonic() - start, 2), 'peak_rss_kib': int(rss.group(1)) if rss else None, 'swap': int(swap.group(1)) if swap else None, 'error': error, 'group': r['group'], 'attempt': attempt, 'free_bytes': free}
done = set(st['done']); failed = set(st['failed']); running = {}
status = 'complete'
with cf.ThreadPoolExecutor(JOBS) as ex:
    while True:
        stop = shutil.disk_usage(D).free < FLOOR
        if not stop:
            pending = [n for n in m if n not in done and n not in failed and n not in running.values()]
            ready = sorted((n for n in pending if set(m[n]['deps']) <= done), key=lambda x: (m[x]['group'] != 'changed', x))
            # the emitted verifier modules and the layout modules alone first
            for n in ready:
                if len(running) >= JOBS: break
                if m[n]['group'] == 'changed' and running: break
                st['counter'] += 1; a = 'fsw2-%05d' % st['counter']
                running[ex.submit(one, n, a)] = n
                if m[n]['group'] == 'changed': break
        if not running:
            status = 'disk-stop' if stop else ('complete' if len(done) == len(m) else 'complete-with-failures')
            break
        fin, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
        for fu in fin:
            n = running.pop(fu)
            try: rec = fu.result()
            except Exception as e: rec = {'module': n, 'ok': False, 'exit': -1, 'error': 'walk: ' + repr(e)[:300], 'group': m[n]['group']}
            st['attempts'].append(rec)
            if rec['ok']: done.add(n); st['done'].append(n)
            else: failed.add(n); st['failed'].append(n); print('FAIL', json.dumps(rec), flush=True)
            st['status'] = 'running'; save()
            if len(st['attempts']) % 50 == 0: print(time.strftime('%H:%M:%S'), 'done', len(done), 'failed', len(failed), 'of', len(m), flush=True)
blocked = sorted(n for n in m if n not in done and n not in failed)
st.update(status=status, blocked=blocked, free_bytes_end=shutil.disk_usage(D).free); save()
sel = [n for n in m if m[n]['group'] == 'selected']
print('summary', status, 'done', len(done), 'failed', len(failed), 'blocked', len(blocked), 'of', len(m), '| selected done', sum(1 for n in sel if n in done), 'of', len(sel), flush=True)
