#!/usr/bin/env python3
"""Status: target not yet established. Tool record, nothing proved.
Small evidence collection; no Lean invocation or proof-lane writes.
"""
from pathlib import Path
import hashlib, json, shutil, sys
sys.dont_write_bytecode=True
W=Path('/home/dombarker/project-offloads/future-version-20261111'); D=W/'x21'; E=D/'record'
sys.path.insert(0,str(W/'x7/bin'))
import fv_package_joint as step
E.mkdir(exist_ok=False)
step.save(E/'STATUS.json',{'status':step.STATUS})
for p in [D/'bin-before.sha256',D/'plants.txt',D/'type-plant.log',D/'type-plant.diff.txt',D/'reproduce.log',D/'reproduce.exit',D/'failed-package-01.log',D/'failed-package-01.exit',D/'d634-copy-raw-before.json',D/'type-plant-raw-before.json']:
    shutil.copyfile(p,E/p.name)
# Pre-existing drivers include all recursive files, even pyc and fixture inputs.
before=step.manifest(D/'bin-before')
after=step.manifest(W/'x7/bin',before)
step.equal(after,before,'G-driver-unchanged')
step.save(E/'bin-after-originals.json',after)
with (E/'bin-after.sha256').open('w') as f:
    for n,sha in sorted(step.manifest(W/'x7/bin').items()): f.write(sha+'  ./'+n+'\n')
step.save(E/'installed.json',{p.name:step.digest(p) for p in sorted((W/'x7/bin').glob('fv_package_joint*'))})
shutil.copytree(D/'runs/d634-copy/joint',E/'joint',ignore=shutil.ignore_patterns('out'))
shutil.copytree(D/'failed-package-01',E/'failed-package-01')
for label, root in [('packaged-sources', D/'runs/d634-copy/joint/src'), ('x19-sources', W/'x19/final03/src')]:
    with (E/(label+'.sha256')).open('w') as f:
        for name, sha in step.manifest(root).items(): f.write(sha+'  '+name+'\n')
for stage in ['before', 'after']:
    values=json.loads((E/'joint'/('raw-'+stage+'.json')).read_text())
    with (E/('raw-'+stage+'.sha256')).open('w') as f:
        for name, sha in sorted(values.items()): f.write(sha+'  '+name+'\n')
receipts=E/'receipts'; receipts.mkdir()
rows=['Status: target not yet established','attempt\texit\tcgroup_peak_bytes\twall\tpeak_RSS_KiB\tswaps']
for p in sorted((W/'receipts').glob('X21-*')):
    shutil.copytree(p,receipts/p.name)
    def read(n): return (p/n).read_text().strip() if (p/n).exists() else 'unavailable'
    import re
    time=read('time.log')
    def field(pattern):
        m=re.search(pattern,time); return m.group(1) if m else 'unavailable'
    rows.append('\t'.join([p.name,read('exit'),read('cgroup_memory_peak'),field(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)'),field(r'Maximum resident set size \(kbytes\): (\d+)'),field(r'Swaps: (\d+)')]))
(E/'receipts-summary.tsv').write_text('\n'.join(rows)+'\n')
# Read-only dependency hashes, acquired after the build; X20's own manifests retain
# the prior build provenance. Do not suggest these are a new coherent replay.
step.save(E/'aeneas-objects-after.json',step.manifest(W/'x20/aeneas-objs'))
step.save(E/'aeneas-sources-after.json',step.manifest(W/'x20/aeneas-lib'))
for name in ['patched-library-objects.sha256','source-inputs.sha256','joint-lean-path.txt','packages-path.txt']:
    p=W/'x20'/name
    if p.exists(): shutil.copyfile(p,E/('x20-'+name))
shutil.copyfile(W/'fv_slot.sh',E/'fv_slot.sh')
step.save(E/'record.sha256.json',step.manifest(E))
print('Status: target not yet established; G-driver-unchanged PASS; records',len(rows)-2)
