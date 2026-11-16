#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import shutil,hashlib,tarfile
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x20';E=D/'collected';E.mkdir(exist_ok=False)
(D/'g-inventory-report.txt').write_text('Status: target not yet established. Strict real G-inventory FAIL; gate allowance unchanged.\n'+(W/'receipts/X20-gate-inventory-03/stdout.log').read_text())
for pattern in ['*.txt','*.tsv','*.sha256','*.diff','*.json','exits.jsonl','*-launch.log','chain*.log']:
 for p in D.glob(pattern):
  if p.is_file():shutil.copy2(p,E/p.name)
for dirname in ['scripts','axioms','logs']:
 for p in (D/dirname).rglob('*'):
  if not p.is_file() or '__pycache__' in str(p):continue
  q=E/dirname/p.relative_to(D/dirname);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
for dirname in ['audit','audit2','audit3','audit4','inventory-probe','inventory-pp-probe','inventory-full-pp-probe','plants','mixed-probe']:
 for p in (D/dirname).rglob('*'):
  if p.is_file() and (p.suffix=='.lean' or p.name.endswith('.jsonl.gz')):
   q=E/dirname/p.relative_to(D/dirname);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
for rel in ['ModuleInventory.lean','src/Aeneas/Data/Discriminant.lean','src/Aeneas/Data.lean','src/Aeneas.lean']:
 p=D/'unpatched-control'/rel;q=E/'unpatched-control'/rel;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
for name in ['DuplicateA','DuplicateB','DuplicatePlant','JointSmoke']:
 p=D/f'joint/src/{name}.lean';q=E/'joint-sources'/p.name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
for p in (W/'receipts').glob('X20-*'):
 shutil.copytree(p,E/'receipts'/p.name)
(E/'STATUS.txt').write_text('Status: target not yet established. Tool record, nothing proved. Every artifact in this record inherits this status.\n')
(E/'collected.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(E))+'\n' for p in sorted(E.rglob('*')) if p.is_file()))
with tarfile.open(D/'evidence.tar.gz','w:gz') as t:t.add(E,arcname='host-record')
print('archive bytes',(D/'evidence.tar.gz').stat().st_size)
