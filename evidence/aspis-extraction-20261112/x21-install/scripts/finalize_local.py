#!/usr/bin/env python3
"""Status: target not yet established. Tool record, nothing proved.
Verify transferred evidence and refresh the completed collection receipt summary.
"""
from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent.parent; E=D/'host-record'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
original=json.loads((E/'record.sha256.json').read_text())
checked=0
for name,expected in original.items():
    # Collection cannot capture its own final status; it was refreshed after exit.
    if name.startswith('receipts/X21-collect-01/'): continue
    source = E/'receipts-summary-collected.tsv' if name=='receipts-summary.tsv' else E/name
    assert sha(source)==expected,name
    checked+=1
for name,expected in json.loads((E/'installed.json').read_text()).items():
    assert sha(D/'scripts'/name)==expected,name
assert (E/'raw-before.sha256').read_bytes()==(E/'raw-after.sha256').read_bytes()
assert (E/'packaged-sources.sha256').read_bytes()==(E/'x19-sources.sha256').read_bytes()
before={line.split('  ',1)[1].removeprefix('./'):line.split('  ',1)[0] for line in (E/'bin-before.sha256').read_text().splitlines()}
assert before==json.loads((E/'bin-after-originals.json').read_text())
objects=json.loads((E/'aeneas-objects-after.json').read_text())
expected={line.split('  ',1)[1].split('/x20/aeneas-objs/',1)[1]:line.split('  ',1)[0] for line in (E/'x20-patched-library-objects.sha256').read_text().splitlines()}
assert objects==expected,'X20 objects differ from X20 recorded manifest'
rows=['Status: target not yet established','attempt\texit\tcgroup_peak_bytes\twall\tpeak_RSS_KiB\tswaps']
for p in sorted((E/'receipts').iterdir()):
    def read(n): return (p/n).read_text().strip()
    time=read('time.log')
    def field(pattern):
        m=re.search(pattern,time); assert m,(p,pattern); return m.group(1)
    assert read('limits.txt').splitlines()[1]=='memory.max 8589934592'
    assert 'memory.swap.max 0' in read('limits.txt')
    rows.append('\t'.join([p.name,read('exit'),read('cgroup_memory_peak'),field(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)'),field(r'Maximum resident set size \(kbytes\): (\d+)'),field(r'Swaps: (\d+)')]))
(E/'receipts-summary.tsv').write_text('\n'.join(rows)+'\n')
report={'status':'target not yet established','transferred_manifest_files_checked':checked,'installed_files_checked':len(json.loads((E/'installed.json').read_text())),'original_driver_files_checked':len(before),'raw_file_hashes_equal':True,'packaged_Lean_hashes_equal':True,'x20_object_files_equal_to_X20_record':len(objects),'attempts':len(rows)-2,'collection_receipt':'refreshed after completed exit; original record.sha256.json retains the in-flight collection snapshot'}
(E/'local-validation.json').write_text(json.dumps(report,indent=2)+'\n')
with (E/'FINAL-SHA256SUMS').open('w') as f:
    for p in sorted(E.rglob('*')):
        if p.is_file() and p.name!='FINAL-SHA256SUMS': f.write(sha(p)+'  '+str(p.relative_to(E))+'\n')
print(json.dumps(report,indent=2))
