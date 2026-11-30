#!/usr/bin/env python3
"""Restore the missing pinned Rust-only dependency closure, byte for byte.

No selected crate is changed. deploy_rust.sh maps these sources to the
original manifest paths in the archived build tree.
"""
import csv, hashlib, pathlib, re, subprocess
ROOT=pathlib.Path(__file__).resolve().parents[3]
REV='c88da9f6fbd'
BASE='docs/research/v8-r0-zk-20261009/'
paths=subprocess.check_output(['git','ls-tree','-r','--name-only',REV,BASE+'z4',BASE+'c3/check',BASE+'c3/build'],cwd=ROOT,text=True).splitlines()
keep=[]
for p in paths:
 r=p.removeprefix(BASE)
 if r.startswith('z4/') and len(pathlib.PurePosixPath(r).parts)==2 and (p.endswith('.rs') or p.endswith('/Cargo.toml')):
  keep.append(p)
 elif r in ('c3/check/Cargo.toml','c3/check/src/lib.rs','c3/build/Cargo.toml','c3/build/src/lib.rs'):
  keep.append(p)
keep.append(BASE+'refine/diffharness/tests/glue_gen.rs')
out=ROOT/'evidence/satisfier-20261127/gen/vendor'
rows=[]
for p in keep:
 b=subprocess.check_output(['git','show',REV+':'+p],cwd=ROOT)
 if re.search(rb'/home/|/Users/|100[.]108[.]|dom' + rb'barker',b):
  raise RuntimeError('private path or identity in pinned source: '+p)
 dest=out/p;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
 rows.append((p,str(dest.relative_to(ROOT)),REV,hashlib.sha256(b).hexdigest()))
with (ROOT/'evidence/satisfier-20261127/RUST-VENDOR.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('build_path','source_path','origin_revision','sha256'));w.writerows(rows)
print('Pinned Rust dependency files:',len(rows))
