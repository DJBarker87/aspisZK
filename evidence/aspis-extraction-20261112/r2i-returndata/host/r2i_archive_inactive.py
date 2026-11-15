#!/usr/bin/env python3
"""Status: target not yet established. Reclaim only redundant historical result
copies in inactive task source trees; preserve possible private-key files.
All bytes archived and verified first; possible keys retained in place.
"""
import csv,hashlib,json,re,tarfile
from pathlib import Path
w=Path('/home/dombarker/project-offloads/future-version-20261111/r2i')
status='Status: target not yet established'
roots=[w/n for n in ['src-6d34780d5d0','src-base','sequence-source','src-21257e92f27','src-7f9d3f9205b']]
for root in roots:
 archive=w/(root.name+'.retained.tar.gz')
 with tarfile.open(str(archive)+'.new','w:gz') as t:t.add(root,arcname=root.name)
 Path(str(archive)+'.new').rename(archive)
 with tarfile.open(archive,'r:gz') as t:
  for member in t:
   if member.isfile():
    assert hashlib.sha256(t.extractfile(member).read()).digest()==hashlib.sha256((root.parent/member.name).read_bytes()).digest()
name_key=re.compile(r'keypair|wallet|secret|private.?key|mnemonic|(^|/)id\.json$',re.I)
body_key=re.compile(rb'keypair|secret[_ -]?key|private[_ -]?key|mnemonic|seed_phrase|BEGIN [A-Z ]*PRIVATE KEY',re.I)
rows=[];freed=0
for root in roots:
 assert root.is_relative_to(w) and root.name.startswith(('src-','sequence-')) and root.is_dir()
 for p in sorted(root.rglob('*')):
  if not p.is_file() or p.is_symlink():continue
  raw=p.read_bytes();keep=bool(name_key.search(str(p.relative_to(root))) or body_key.search(raw))
  if p.suffix=='.json':
   try:
    value=json.loads(raw)
    if isinstance(value,list) and len(value) in (32,64) and all(type(x) is int and 0<=x<=255 for x in value):keep=True
    if isinstance(value,str):keep=True
   except (ValueError,UnicodeDecodeError):keep=True
  row=[status,str(p),'retained possible key' if keep else 'archived inactive file',len(raw),hashlib.sha256(raw).hexdigest()]
  rows.append(row)
  if not keep:p.unlink();freed+=len(raw)
with (w/'results/archive-inactive.tsv').open('w') as f:
 writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(['status','path','action','bytes','sha256']);writer.writerows(rows)
print(status);print('bytes reclaimed',freed,'files retained',sum(r[2].startswith('retained') for r in rows))
