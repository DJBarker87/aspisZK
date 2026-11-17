#!/usr/bin/env python3
"""Status: target not yet established. Reject a stale predecessor output root."""
import hashlib,json,pathlib,subprocess,sys
w=pathlib.Path.home()/'project-offloads/future-version-20261111/wallet-3'
source=(w/'audit_exports.py').read_text();old="project-offloads/future-version-20261111/wallet-3'"
assert source.count(old)==1
mutant=source.replace(old,"project-offloads/future-version-20261111/wallet-2'",1)
r=subprocess.run([sys.executable,'-','local-10'],input=mutant,text=True,capture_output=True)
assert r.returncode==1 and 'AssertionError' in r.stderr
assert not (w.parent/'wallet-2/local-10/public/export-audit.json').exists()
subprocess.run([sys.executable,str(w/'audit_exports.py'),'local-10'],check=True)
report=dict(status='target not yet established',source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest(),plant='FIRE',plant_exit=1,real='PASS',real_exit=0,predecessor_output_absent=True)
(w/'export-route-plant.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
