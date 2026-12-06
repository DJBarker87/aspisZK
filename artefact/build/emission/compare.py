#!/usr/bin/env python3
"""Compare freshly packaged emissions with the published SHA256SUMS, file by file. Exit 0 iff every published file
exists in the fresh package with the same sha256 and the fresh package has no extra .lean file.
usage: compare.py <fresh packages dir> <published packages dir>"""
from pathlib import Path
import hashlib, sys

fresh, pub = Path(sys.argv[1]), Path(sys.argv[2])
bad = 0
for p in ('verifier', 'pool', 'client-default', 'client-quick'):
    want = dict(reversed(l.split('  ', 1)) for l in (pub / p / 'SHA256SUMS').read_text().splitlines() if l.strip())
    have = {str(x.relative_to(fresh / p)): hashlib.sha256(x.read_bytes()).hexdigest()
            for x in sorted((fresh / p / 'src').rglob('*.lean'))}
    for f in sorted(set(want) | set(have)):
        ok = want.get(f) == have.get(f)
        bad += not ok
        print(('SAME ' if ok else 'DIFF ') + p + ' ' + f + ' published=' + str(want.get(f)) + ' fresh=' + str(have.get(f)))
print('ALL EMISSIONS BYTE-IDENTICAL' if bad == 0 else f'{bad} FILES DIFFER')
sys.exit(1 if bad else 0)
