#!/usr/bin/env python3
"""Apply CHANGES.tsv, verifying both endpoints. Supply the preserved experiment directory.

Run from the repository root: python3 PATH/apply.py EXPERIMENT [--check]
Only canonical paths in the table are written; duplicate copies are retained.
"""
import csv, hashlib, pathlib, subprocess, sys, tempfile
root = pathlib.Path.cwd()
experiment = pathlib.Path(sys.argv[1])
check = '--check' in sys.argv[2:]
table = pathlib.Path(__file__).with_name('CHANGES.tsv')
def digest(b): return hashlib.sha256(b).hexdigest()
def blob(rev, path): return subprocess.check_output(['git', 'show', rev + ':' + path])
for row in csv.DictReader(table.open(), delimiter='\t'):
    path = root / row['path']
    current = path.read_bytes() if path.exists() else blob('HEAD', row['path'])
    if digest(current) == row['sha256 after']: continue
    if check: raise SystemExit('Not applied: ' + row['module'])
    assert digest(current) == row['sha256 before'], row['module']
    source = row['source of new bytes']
    if source.startswith('git:'):
        _, rev, origin = source.split(':', 2)
        result = blob(rev, origin)
    elif source.startswith('remove:'):
        text = current.decode(); declaration = source.split(':')[1]
        start = text.index('theorem ' + declaration)
        doc = text.rfind('/--', 0, start)
        if doc >= 0 and text[doc:start].count('-/') == 1 and not text[doc:start].split('-/', 1)[1].strip():
            start = doc
        end = text.index('\n#print axioms ' + declaration, start)
        stop = text.index('\n', end + 1)
        result = (text[:start] + text[stop + 1:]).encode()
    else:
        result = (experiment / source).read_bytes()
        base = blob(row['base revision'], row['path'])
        assert digest(base) == row['base sha256']
        if row['mode'] == 'EXACT': assert current == base
        elif row['mode'] == 'RE-DERIVED':
            with tempfile.TemporaryDirectory() as directory:
                files = [pathlib.Path(directory) / n for n in ('tip', 'base', 'scratch')]
                for f, b in zip(files, (current, base, result)): f.write_bytes(b)
                result = subprocess.check_output(['git', 'merge-file', '-p', *map(str, files)])
    assert digest(result) == row['sha256 after'], row['module']
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(result)
print('Verified all canonical after hashes')
