"""Status: target not yet established. Local receipt and transported-file audit; not a host run."""
from pathlib import Path
import sys,hashlib
print('Status: target not yet established')
r=Path(sys.argv[1]);entries=[]
for l in (r/'results/host-files.sha256').read_text().splitlines():
 h,n=l.split('  ',1)
 if n.startswith(('bin/','pkg/','rust/')):p=r/n
 elif n.startswith('runs/'):p=r/'results'/n
 else:continue
 entries.append((p,h))
def check(es):
 for p,h in es:assert p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==h,p
bad=list(entries);bad[0]=(bad[0][0],'0'*64)
try:check(bad)
except AssertionError:print('PLANT changed transported-file hash rejected')
else:raise AssertionError('missed hash plant')
check(entries);print('REAL',len(entries),'transported package/harness/script/run files match host hashes')
rs=sorted((r/'results/receipts').iterdir());assert len(rs)==12
for p in rs:
 expected='1' if p.name=='F1B-sourcecheck-1' else '0';assert (p/'exit').read_text().strip()==expected,p
 assert 'Swaps: 0' in (p/'time.log').read_text(),p
 for l in (p/'memory_events').read_text().splitlines():
  k,v=l.split()
  if k.startswith('oom'):assert int(v)==0,p
print('REAL 12 completed receipts; sourcecheck-1 alone exits 1; no swaps or OOM events')
ts=sorted((r/'results/runs').rglob('*.time'))
assert len(ts)==36,len(ts)
for p in ts:assert 'Exit status: 0' in p.read_text(),p
print('REAL 36 runtime timing records exit 0: nine Lean entry, nine Rust, nine direct adapter, nine ELF')
a=(r/'results/identity/verify-reached.txt').read_bytes();b=(r/'results/identity/intermediate-reached.txt').read_bytes();assert a==b
assert len(a.splitlines())==954
assert hashlib.sha256(a).hexdigest()=='d1189378bf05e52c2db6b6c4ca8f28df115ca01c04f3c8ccf312a0edf5b8e043'
print('REAL both 954-name reached lists match recorded hash')
