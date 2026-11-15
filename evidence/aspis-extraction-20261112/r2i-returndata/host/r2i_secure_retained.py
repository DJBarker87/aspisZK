"""Status: target not yet established. Tighten permissions of retained lane copies.
No key is removed, balance/authority changed or refund attempted.
"""
import csv,os
from pathlib import Path
w=Path('/home/dombarker/project-offloads/future-version-20261111/r2i')
os.umask(0o077)
paths=set(w.glob('*.gz'))
for name in ['legacy-prune.tsv','archive-inactive.tsv','archive-auxiliary.tsv']:
 for row in csv.DictReader((w/'results'/name).open(),delimiter='\t'):
  if row['action'].startswith('retained'):
   p=Path(row['path']);assert p.is_relative_to(w)
   if p.is_file() and not p.is_symlink():paths.add(p)
for p in paths:
 assert p.is_relative_to(w) and not p.is_symlink()
 p.chmod(0o600)
 assert p.stat().st_mode&0o777==0o600
print('Status: target not yet established')
print('retained files/archive copies restricted to owner:',len(paths))
