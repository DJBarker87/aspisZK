#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import hashlib,json
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x20';B=W/'x3/aeneas-src/backends/lean'
paths=list((D/'scripts').glob('*'))+list((D/'aeneas-lib').rglob('*.lean'))
paths += [B/x for x in ['lean-toolchain','lake-manifest.json','lakefile.lean']]
paths += list((B/'.lake/build/lib/lean').rglob('*'))
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 paths+=list((W/f'x7/runs/d634ff96a62/{prog}/aeneas/raw/{ns}').glob('*.lean'))
 paths+=list((W/f'x7/runs/d634ff96a62/{prog}/native/out/{ns}').glob('*.olean*'))
paths+=list((W/'x19/final03/src').rglob('*.lean'))
paths+=[Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean']
(D/'inputs.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in sorted(set(paths)) if p.is_file()))

(D/'patched-library-objects.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in sorted((D/'aeneas-objs').rglob('*')) if p.is_file()))
