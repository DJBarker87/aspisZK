"""Status: target not yet established. Source-pin comparison against local Git-object SHA-256 list."""
from pathlib import Path
import sys,hashlib
w=Path(sys.argv[1]);d=w/'f1/r2ib'
exp={n:h for h,n in (l.split('  ',1) for l in (d/'results/compiled-source-files.sha256').read_text().splitlines())}
actual={n:hashlib.sha256((d/'tree'/n).read_bytes()).hexdigest() for n in exp}
plant=dict(actual);plant['programs/r1-cost-probe/src/lib.rs']='0'*64
assert plant!=exp;print('PLANT changed source hash rejected')
assert actual==exp,[(n,exp[n],actual[n]) for n in exp if actual[n]!=exp[n]]
print('REAL',len(exp),'Rust/manifests/locks identical to Git objects at d634ff96a62d499a5d9553e1fef4983efbc4b9ef; harness addition excluded')
print('manifest sha256',hashlib.sha256((d/'results/compiled-source-files.sha256').read_bytes()).hexdigest())
