"""Generate the selected Rust experiment locally without building it."""
from pathlib import Path
import subprocess, shutil, sys, os
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
subprocess.run([sys.executable,here/'generate.py','25',out,'mixed'],check=True)
work=out/'work'
src=Path('crates/aspis-r1-cost-probe/src')
core=Path('crates/aspis-core/src/field/wide_exact.rs')
os.chdir(work)
shutil.copy(here/'terminal.py',work)
for path in (src/'weights.rs',src/'sampler.rs',src/'host_commitment.rs',core):
    path.parent.mkdir(exist_ok=True,parents=True)
    path.write_bytes(subprocess.check_output(['git','show','43efee80665356da7e07ca4cbb9617f7f1f01cbc:'+str(path)],cwd=here))
Path('clean').mkdir()
for path in (src/'one_tx.rs',src/'weights.rs',src/'sampler.rs',core):
    shutil.copy(path,'clean')
shutil.copy(src/'prover.rs','prover.orig')
Path('domain').mkdir()
for script in ('terminal_domain.py','terminal_domain_guard.py','terminal_domain_oct.py','terminal_domain_line.py','terminal_domain_lanes.py','terminal_domain_reduce.py'):
    subprocess.run([sys.executable,'-B',here/script],check=True)
    shutil.copy(src/'one_tx.rs',Path('domain')/(script+'.rs'))
if os.getenv('COUNT','19')!='19':
    subprocess.run([sys.executable,'-B',here/'terminal_domain_chunks.py'],check=True)
