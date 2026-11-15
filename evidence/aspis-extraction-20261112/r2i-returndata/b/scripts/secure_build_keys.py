#!/usr/bin/env python3
"""Status: target not yet established. Retain build-tool keys; print public inventory only."""
import csv,json,os,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
assert root==Path('/home/dombarker/project-offloads/future-version-20261111/r2ib')
alphabet='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
def b58(b):
 n=int.from_bytes(b,'big');out=''
 while n:n,r=divmod(n,58);out=alphabet[r]+out
 return '1'*(len(b)-len(b.lstrip(b'\0')))+out
rows=[]
for p in sorted(root.rglob('*keypair*.json')):
 assert not p.is_symlink(),p
 data=json.loads(p.read_text())
 if not (isinstance(data,list) and len(data)==64 and all(type(x)is int and 0<=x<=255 for x in data)):continue
 os.chmod(p,0o600)
 os.chmod(p.parent,0o700)
 rows.append(['Status: target not yet established',str(p.relative_to(root)),b58(bytes(data[32:])), '0600','retained; no cleanup/refund attempted'])
path=root/'results/build-key-public-inventory.tsv';tmp=path.with_suffix('.tsv.new')
with tmp.open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','path','public_key','mode','action']);w.writerows(rows)
tmp.replace(path)
print('Status: target not yet established; retained and restricted',len(rows),'build key files; public-only inventory recorded')
