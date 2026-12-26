"""Batch adjacent canonical ranges with identical limb checks."""
import subprocess, sys
from pathlib import Path
subprocess.run([sys.executable,'scan_opt.py',sys.argv[1]],check=True)
p=Path('crates/aspis-r1-cost-probe/src/candidate.rs')
s=p.read_text()
i=s.index('    let mut ok = limbs_ok(')
j=s.index('        && limbs_ok(&proof[compact::OFF_ROUND1',i)
s=s[:i]+'''    let mut ok = limbs_ok(&proof[compact::OFF_Y1..compact::OFF_FOLDED_ROOT])
'''+s[j:]
p.write_text(s)
subprocess.run([sys.executable,'parent4.py','fixed'],check=True)
