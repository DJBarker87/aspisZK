#!/usr/bin/env python3
"""Status: target not yet established. Tool record, nothing proved.
Run once after installation; plants precede the real driver invocation.
"""
from pathlib import Path
import hashlib, json, shutil, subprocess, sys
sys.dont_write_bytecode = True
W=Path('/home/dombarker/project-offloads/future-version-20261111')
D=W/'x21'
sys.path.insert(0,str(W/'x7/bin'))
import fv_package_joint as step
baseline=json.loads((W/'x7/bin/fv_package_joint_inputs.json').read_text())['sha256']
original=W/'x7/runs/d634ff96a62'
rawnames=[str(Path(p).relative_to(original)) for p in baseline if Path(p).is_relative_to(original) and not Path(p).is_relative_to(original/'tree')]
# Copy only the eight raw Lean files and two externals tables; no objects.
for label in ['d634-copy','type-plant']:
    root=D/'runs'/label
    root.mkdir(parents=True,exist_ok=False)
    for name in rawnames:
        target=root/name; target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(original/name,target)
    step.save(D/(label+'-raw-before.json'),step.manifest(root))
# Change an actual external type, not a dump record or comment.
p=D/'runs/type-plant/pool/aeneas/raw/AspisX2/TypesExternal_Template.lean'
s=p.read_text(); old='axiom solana_pubkey.Pubkey : Type'; new='axiom solana_pubkey.Pubkey : Nat'
assert s.count(old)==1
p.write_text(s.replace(old,new,1))
(D/'type-plant.diff.txt').write_text('Status: target not yet established\n- '+old+'\n+ '+new+'\n')
with (D/'type-plant.log').open('w') as log:
    rc=subprocess.run(['bash',str(W/'x7/bin/fv_package_joint.sh'),str(D/'runs/type-plant'),'--attempt-prefix','X21-type-plant','--package-only'],stdout=log,stderr=subprocess.STDOUT).returncode
assert rc!=0 and not (D/'runs/type-plant/joint').exists()
receipt=(W/'receipts/X21-type-plant-package/stderr.log').read_text()
assert 'audited input mismatch; packaging REFUSED' in receipt and str(p) in receipt
rows=['Status: target not yet established',f'G-reproduce actual external-type plant REJECTED: driver exit {rc}, no joint output']
# Exercise the very same manifest/equality predicate on independently valid files.
for label in ['driver','raw','sources']:
    root=D/'plants'/label; root.mkdir(parents=True,exist_ok=False)
    (root/'one').write_text('original\n')
    before=step.manifest(root)
    (root/'one').write_text('planted\n')
    try: step.equal(step.manifest(root,before),before,label)
    except RuntimeError as e: rows.append(label+' changed-byte plant FIRED: '+str(e))
    else: raise RuntimeError(label+' plant escaped')
    (root/'one').write_text('original\n')
    step.equal(step.manifest(root,before),before,label)
    rows.append(label+' restored fixture PASS')
(D/'plants.txt').write_text('\n'.join(rows)+'\n')
print('\n'.join(rows))
