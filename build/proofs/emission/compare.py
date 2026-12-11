#!/usr/bin/env python3
"""Compare freshly packaged emissions with published ones, file by file.

usage: compare.py --selected <fresh packages dir> <selection.tsv>
       compare.py <fresh packages dir> <published packages dir>
         exit 0 iff every published file exists in the fresh package with the same sha256 and the fresh package has
         no extra .lean file.
       compare.py --source-lines-only <fresh packages dir> <published package sources dir>
         for a repin that moves source files: exit 0 iff every file has the same lines as the published file except
         generated `Source:` comment lines (same line count, same positions). The published package sources dir holds
         <package>/src/<NS>/<Module>.lean copies of the published files.
"""
from pathlib import Path
import csv, hashlib, re, sys

PKGS = ('verifier', 'pool', 'client-quick')  # client-default retired 8 December 2026
args = sys.argv[1:]
source_only = args[:1] == ['--source-lines-only']
selected = args[:1] == ['--selected']
if selected or source_only:
    args = args[1:]
fresh, pub = Path(args[0]), Path(args[1])
if selected:
    with pub.open() as f:
        selection = {row['module']: row['sha256'] for row in csv.DictReader(f, delimiter='\t')}
    namespaces = {'pool': ('AspisX2', 'AspisShared'), 'verifier': ('AspisX1', 'AspisShared'),
                  'client-quick': ('ProverAspis',)}
bad = 0
for p in PKGS:
    have = {str(x.relative_to(fresh / p)): x for x in sorted((fresh / p / 'src').rglob('*.lean'))}
    if not source_only:
        if selected:
            want = {f"src/{ns}/{part}.lean": selection[ns + "." + part]
                    for ns in namespaces[p]
                    for part in (("TypesExternal", "FunsExternal") if ns == "AspisShared"
                                 else ("Types", "TypesExternal", "Funs", "FunsExternal"))}
        else:
            want = dict(reversed(l.split('  ', 1)) for l in (pub / p / 'SHA256SUMS').read_text().splitlines() if l.strip())
        hh = {f: hashlib.sha256(x.read_bytes()).hexdigest() for f, x in have.items()}
        for f in sorted(set(want) | set(hh)):
            ok = want.get(f) == hh.get(f)
            bad += not ok
            print(('SAME ' if ok else 'DIFF ') + p + ' ' + f + ' published=' + str(want.get(f)) + ' fresh=' + str(hh.get(f)))
        continue
    want = {str(x.relative_to(pub / p)): x for x in sorted((pub / p / 'src').rglob('*.lean'))}
    for f in sorted(set(want) | set(have)):
        if f not in want or f not in have:
            bad += 1
            print('MISSING ' + p + ' ' + f)
            continue
        a, b = want[f].read_bytes().split(b'\n'), have[f].read_bytes().split(b'\n')
        if len(a) != len(b):
            bad += 1
            print(f'DIFF {p} {f} line count {len(a)} -> {len(b)}')
            continue
        diff = [i for i, (x, y) in enumerate(zip(a, b)) if x != y]
        real = [i for i in diff if not (re.match(rb'\s*Source:', a[i]) and re.match(rb'\s*Source:', b[i]))]
        bad += bool(real)
        print(('DIFF ' if real else 'SAME ') + f'{p} {f} source-lines-changed={len(diff) - len(real)} other-lines-changed={len(real)}')
print('ALL EMISSIONS BYTE-IDENTICAL' if bad == 0 and not source_only else
      'ALL EMISSIONS IDENTICAL EXCEPT SOURCE COMMENT LINES' if bad == 0 else f'{bad} FILES DIFFER')
sys.exit(1 if bad else 0)
