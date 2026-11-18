#!/usr/bin/env python3
"""Status: target not yet established. F2R byte/error controls on new emission."""
from pathlib import Path
import os,subprocess
W=Path.home()/'project-offloads/future-version-20261111';D=W/'f2-r3a'
out=D/'plants';out.mkdir()
for kind in ('byte','error'):
 lines=(D/'full/fx/transfer-settle.fixture').read_text().splitlines()
 prefix='return_data ' if kind=='byte' else 'verifier '
 i=next(i for i,l in enumerate(lines) if l.startswith(prefix));f=lines[i].split()
 if kind=='byte':
  b=bytearray.fromhex(f[2]);b[8]^=1;f[2]=b.hex()
 else: f[2]='Custom(4243)'
 lines[i]=' '.join(f);p=out/(kind+'.fixture');p.write_text('\n'.join(lines)+'\n')
 with (out/(kind+'.lean')).open('w') as h:
  subprocess.run([str(D/'build/f2run')],env={**os.environ,'F2_FIXTURE':str(p)},stdout=h,check=True)
 r=subprocess.run(['python3','-I',str(W/'f2/bin/f2_compare.py'),kind,str(out/(kind+'.lean')),str(D/'full/fx/transfer-settle.rust')],capture_output=True,text=True)
 (out/(kind+'.compare')).write_text(r.stdout+r.stderr);print(r.stdout,end='')
 assert r.returncode==1
