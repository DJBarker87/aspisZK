"""Compile a selected closure in an isolated Lake workspace with a warm cache."""
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

jobs = json.loads(Path('jobs.json').read_text())
expected = {p: digest for digest, p in
            (line.split() for line in Path('sources.sha256').read_text().splitlines())}
limit = int(os.getenv('JOBS', '2'))
if not 1 <= limit <= 3 or os.environ['LEAN_PATH'].split(':')[0] != str(Path('lib').resolve()):
    raise SystemExit('Set JOBS=1..3 and put the absolute working lib directory first in LEAN_PATH')


def path(m):
    return m.replace('.', '/')


def obj(m):
    return Path('lib') / (path(m)+'.olean')


def key(m):
    return Path('logs') / (m+'.key')


# Lean resolves the first directory for each module root. Share unmodified
# modules by symlink and compile the changed ones in our own directory.
for root in sorted({m.split('.')[0] for m in jobs}):
    for cache in os.environ['LEAN_PATH'].split(':')[1:]:
        folder = Path(cache)/root
        if not folder.is_dir() or folder.resolve() == (Path('lib')/root).resolve():
            continue
        for p in folder.rglob('*.olean'):
            m = '.'.join(p.relative_to(cache).with_suffix('').parts)
            if m not in jobs and not obj(m).exists():
                obj(m).parent.mkdir(parents=True, exist_ok=True)
                obj(m).symlink_to(p.resolve())

hashes = {}
for m, ds in jobs.items():
    if obj(m).is_symlink():
        obj(m).unlink()
    name = path(m)+'.lean'
    source = (Path('src')/name).read_bytes()
    if hashlib.sha256(source).hexdigest() != expected[name]:
        raise SystemExit('Source mismatch in '+m)
    hashes[m] = hashlib.sha256(source+''.join(hashes[d] for d in ds).encode()).hexdigest()


def run(m):
    if subprocess.run(['bash', 'd1sound/one.sh', path(m)]).returncode:
        return False
    key(m).write_text(hashes[m])
    return True


todo = set()


def add(m):
    if m in todo:
        return
    todo.add(m)
    for d in jobs[m]:
        add(d)


for m in sys.argv[1:] or jobs:
    add(m)
todo = {m for m in todo if not (obj(m).is_file() and key(m).exists()
                                 and key(m).read_text() == hashes[m])}
bad = set()
active = {}
with ThreadPoolExecutor(limit) as pool:
    while todo:
        for m, deps in jobs.items():
            if len(active) >= limit:
                break
            if m in todo and m not in bad and m not in active.values() and not todo.intersection(deps):
                active[pool.submit(run, m)] = m
        if not active:
            break
        for f in wait(active, return_when=FIRST_COMPLETED)[0]:
            m = active.pop(f)
            if f.result():
                todo.remove(m)
            else:
                bad.add(m)
print('failed', sorted(bad), 'remaining', len(todo))
sys.exit(bool(todo))
