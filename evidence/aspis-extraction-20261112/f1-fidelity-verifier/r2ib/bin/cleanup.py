"""Status: target not yet established. Reclaim only this lane's completed host compiler target."""
from pathlib import Path
import sys,shutil,subprocess
w=Path(sys.argv[1]);d=w/'f1/r2ib'
for a in ['F1B-rust-1','F1B-program-1','F1B-program-check-1']:
 assert (w/'receipts'/a/'exit').read_text().strip()=='0'
print('before',subprocess.check_output(['du','-sk',str(d)],text=True).strip())
n=d/'native';n.mkdir(exist_ok=True)
p=n/'f1_host';shutil.copy2(d/'target-host/release/examples/f1_host',p.with_suffix('.new'));p.with_suffix('.new').replace(p)
# No key directories or supplied artifacts are touched. Native host cargo target only.
t=d/'target-host';assert t.parent==d and not t.is_symlink();shutil.rmtree(t)
print('after',subprocess.check_output(['du','-sk',str(d)],text=True).strip())
