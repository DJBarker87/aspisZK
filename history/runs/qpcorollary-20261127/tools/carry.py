#!/usr/bin/env python3
"""Carry missing guard sources once, with pinned origin and byte hashes."""
import csv,hashlib,io,pathlib,subprocess
E=pathlib.Path('evidence/qpcorollary-20261127')
def git(*a):return subprocess.check_output(['git',*a])
rev=git('rev-parse','codex/pv-guardcarry-20261126').decode().strip()
files=set(git('ls-tree','-r','--name-only','HEAD').decode().splitlines())
rows=list(csv.DictReader(io.StringIO(git('show',rev+':evidence/guardcarry-20261126/CARRY.tsv').decode()),delimiter='\t'))
out=[]
for r in rows:
 if r['source_path'] in files:
  assert hashlib.sha256(git('show','HEAD:'+r['source_path'])).hexdigest()==r['sha256'],r['module']
  continue
 b=git('show',rev+':'+r['source_path']);assert hashlib.sha256(b).hexdigest()==r['sha256']
 p=E/'vendor-guardcarry'/(r['module']+'.lean');p.parent.mkdir(exist_ok=True);p.write_bytes(b)
 out.append((r['module'],str(p),rev,r['source_path'],r['sha256']))
with (E/'PROVENANCE.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','source_path','origin_commit','origin_path','sha256'));w.writerows(out)
print('Carried missing guard sources:',len(out))
