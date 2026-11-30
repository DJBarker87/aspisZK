#!/usr/bin/env python3
"""Retain only exporter artifacts and its lockfile, never raw host logs."""
import io,os,pathlib,subprocess,sys,tarfile,json,hashlib
E=pathlib.Path(__file__).resolve().parents[1]
label,rev=sys.argv[1:3]
assert label.startswith('r') and label[1:].isdigit()
assert len(rev)==40 and all(c in '0123456789abcdef' for c in rev)
lock_rev=(E/'RUST-DEPS-REV.txt').read_text().strip()
# Use structured argv and a fixed validated remote path; no raw receipt data.
remote=f'export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh"; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 tar -czf - -C project-offloads/satisfier-20261127 exports/{label} {lock_rev}/tree/evidence/satisfier-20261127/gen/Cargo.lock'
r=subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH'],remote],capture_output=True,check=True)
with tarfile.open(fileobj=io.BytesIO(r.stdout),mode='r:gz') as t:
 for m in t.getmembers():
  if not m.isfile():continue
  b=t.extractfile(m).read()
  if m.name.endswith('/gen/Cargo.lock'):
   dest=E/'gen/Cargo.lock'
  else:
   p=pathlib.PurePosixPath(m.name)
   assert p.parts[:2]==('exports',label) and len(p.parts)==3
   dest=(E/'lean'/p.name) if p.name.endswith('.lean') else (E/'cert'/label/p.name)
  dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
root=E/'cert'/label
manifest=json.loads((root/'EXPORT.json').read_text())
for entry in manifest['files']:
 b=((E/'lean'/entry['file']) if entry['file'].endswith('.lean') else (root/entry['file'])).read_bytes()
 assert len(b)==entry['bytes'] and hashlib.sha256(b).hexdigest()==entry['sha256']
 if entry['file'].endswith('.lean'):
  (E/'lean'/entry['file']).write_bytes(b)
print('Retained export',label,'with',len(manifest['files']),'hash-checked artifacts')
