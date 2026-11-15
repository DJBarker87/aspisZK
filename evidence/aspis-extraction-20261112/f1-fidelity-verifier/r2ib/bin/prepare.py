"""Status: target not yet established. Copy source; leave supplied tree read only."""
from pathlib import Path
import shutil,sys,hashlib
w=Path(sys.argv[1]);d=w/'f1/r2ib';s=w/'r2ib/src-d634ff96a62';t=d/'tree';t.mkdir()
for n in ['crates','programs','tools','audit','xtask','docs']:
 if (s/n).is_dir():shutil.copytree(s/n,t/n)
for n in ['Cargo.toml','Cargo.lock','rust-toolchain.toml']:
 if (s/n).exists():shutil.copy2(s/n,t/n)
shutil.copytree(d/'pkg',d/'build/src')
# The supplied observer is a test executable from the previous run; reuse its unchanged runtime by reference.
print('source input',s)
for p in [w/'r2ib/out/deployable-d634ff96a62/artifacts/aspis_r1_cost_probe_program.so',w/'r2ib/out/pool-d634ff96a62/artifacts/aspis_pool.so',w/'f1/r2i/native/f1_svm']:
 print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
with (d/'results/source-files.sha256').open('w') as h:
 for p in sorted(t.rglob('*')):
  if p.is_file():h.write(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(t))+'\n')
