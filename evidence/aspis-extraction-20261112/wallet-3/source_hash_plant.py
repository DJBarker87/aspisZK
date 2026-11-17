#!/usr/bin/env python3
"""Status: target not yet established. Focused source-hash negative, then real."""
import pathlib,subprocess,json,hashlib
w=pathlib.Path.home()/'project-offloads/future-version-20261111/wallet-3'
line=next(s for s in (w/'PINNED-INPUTS.sha256').read_text().splitlines() if '/RealR1_publication.rs' in s)
expected,name=line.split('  ',1);source=(w/'src'/name).read_bytes();assert hashlib.sha256(source).hexdigest()==expected
p=w/'tmp/source-hash-plant.rs';p.write_bytes(source+b'\n// planted source alteration\n')
def check():
 return subprocess.run(['sha256sum','--check','--strict'],input=expected+'  '+str(p)+'\n',text=True,capture_output=True).returncode
assert check()==1
p.write_bytes(source);assert check()==0
r=dict(status='target not yet established',source=name,sha256=expected,plant='FIRE',plant_exit=1,real='PASS',real_exit=0,pinned_sources_modified=False)
(w/'source-hash-plant.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
