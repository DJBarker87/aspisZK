#!/usr/bin/env python3
"""Status: target not yet established. Emitted-only wrong-origin control; no ELF counterpart."""
from pathlib import Path
import os,subprocess
W=Path.home()/'project-offloads/future-version-20261111';D=W/'f2/r2i';out=D/'synthetic-origin';out.mkdir()
s=(D/'full/fx/transfer-settle.fixture').read_text().splitlines()
i=next(i for i,l in enumerate(s) if l.startswith('return_data '));f=s[i].split();f[1]='44'*32;s[i]=' '.join(f)
p=out/'wrong-origin.fixture';p.write_text('\n'.join(s)+'\n')
r=subprocess.run([str(D/'build/f2run')],env={**os.environ,'F2_FIXTURE':str(p)},capture_output=True,text=True,check=True)
(out/'wrong-origin.lean').write_text(r.stdout);assert 'result err Custom(1095966764)' in r.stdout
print('EMITTED ONLY: wrong origin -> InvalidVerifierReturnProgram (0x4153202c)')
