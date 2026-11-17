"""Upload committed source by atomic rename, then run one HOLD-checked scope.
Usage: python3 .../P3-JOIN-R39-BUILD.py Module attempt
"""
from pathlib import Path
import subprocess,sys,tempfile,hashlib
m,a=sys.argv[1:]; remote='dombarker@100.108.41.90'
lane='/home/dombarker/project-offloads/future-version-20261111/p0/parse'
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
p='docs/research/future-version/lean/refine/'+m+'.lean'
b=subprocess.check_output(['git','show',rev+':'+p])
assert Path(p).read_bytes()==b,'Commit source before uploading'
with tempfile.NamedTemporaryFile() as f:
 f.write(b);f.flush()
 subprocess.run(['scp','-q',f.name,remote+':'+lane+'/r39-x20-src/'+m+'.lean.new'],check=True)
subprocess.run(['ssh','-o','BatchMode=yes',remote,
 'mv '+lane+'/r39-x20-src/'+m+'.lean.new '+lane+'/r39-x20-src/'+m+'.lean'],check=True)
r=subprocess.run(['ssh','-o','BatchMode=yes',remote,
 'python3 '+lane+'/r39-compile.py '+m+' '+a+' '+rev])
raise SystemExit(r.returncode)
