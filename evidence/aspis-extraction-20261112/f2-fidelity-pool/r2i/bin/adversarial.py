#!/usr/bin/env python3
"""Status: target not yet established. Actual SBF stand-ins at selected verifier ids."""
from pathlib import Path
import json,subprocess
W=Path.home()/'project-offloads/future-version-20261111';D=W/'f2/r2i';out=D/'adversarial-v2';(out/'specs').mkdir(parents=True)
specs=[]
for kind in ('transfer','withdrawal'):
 base=json.loads((D/f'full/specs/gen/{kind}-settle.spec.json').read_text())
 for mode in ('none','791','793','decode','mismatch','error'):
  spec=json.loads(json.dumps(base));spec['name']=f'standin-{mode}' if kind=='transfer' else f'withdrawal-standin-{mode}'
  for prog in spec['programs']:
   if prog['key']==spec['verifier']['program']: prog['elf']=str(D/f'standin-out-v2/{mode}/f2r_return_standin.so')
  p=out/'specs'/f'{spec["name"]}.spec.json';p.write_text(json.dumps(spec,indent=2)+'\n');specs.append(str(p))
subprocess.run([str(D/'bin-tools/f2_pool_replay'),str(W/'r2i/out/pool-21257e92f27/artifacts/aspis_pool.so'),str(out/'fx'),*specs],check=True)
