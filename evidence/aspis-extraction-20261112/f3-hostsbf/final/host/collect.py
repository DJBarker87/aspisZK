# Status: target not yet established
from pathlib import Path
import hashlib,difflib,json,shutil
w=Path('/home/dombarker/project-offloads/future-version-20261111'); f=w/'f3f'; s=f/'src'; base=w/'r2ib/src-d634ff96a62'; out=f/'record';out.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files=sorted(p.relative_to(s) for root in ['crates','programs','tools'] for p in (s/root).rglob('*') if p.is_file())+[Path('Cargo.toml'),Path('Cargo.lock')]
with (out/'source-files.tsv').open('w') as table,(out/'measurement.patch').open('w') as patch:
 table.write('status\tpath\tbase_sha256\tmeasurement_sha256\n')
 for rel in files:
  a=base/rel;b=s/rel;sa=sha(a) if a.exists() else '-';sb=sha(b)
  table.write(f'Status: target not yet established\t{rel}\t{sa}\t{sb}\n')
  if sa!=sb:
   patch.writelines(difflib.unified_diff(a.read_text().splitlines(True) if a.exists() else [],b.read_text().splitlines(True),fromfile='a/'+str(rel),tofile='b/'+str(rel)))
with (out/'attempts.tsv').open('w') as t:
 t.write('status\tattempt\texit\twall\tpeak_rss_kB\tcgroup_peak_bytes\n')
 for r in sorted((w/'receipts').glob('F3F-*')):
  if not (r/'exit').exists():continue
  time=(r/'time.log').read_text().splitlines(); field=lambda q:next((x.split(': ',1)[1].strip() for x in time if q in x),'?')
  t.write('\t'.join(['Status: target not yet established',r.name,(r/'exit').read_text().strip(),field('Elapsed (wall'),field('Maximum resident'),(r/'cgroup_memory_peak').read_text().strip()])+'\n')
  shutil.copytree(r,out/'receipts'/r.name,dirs_exist_ok=True)
with (out/'artifact-hashes.tsv').open('w') as t:
 t.write('status\tpath\tsha256\n')
 for p in sorted((f/'out').rglob('*')):
  if p.is_file():t.write(f'Status: target not yet established\t{p.relative_to(f)}\t{sha(p)}\n')
with (out/'run-hashes.tsv').open('w') as t:
 t.write('status\tpath\tsha256\n')
 for p in sorted((f/'runs').rglob('*')):
  if p.is_file():t.write(f'Status: target not yet established\t{p.relative_to(f)}\t{sha(p)}\n')
print('Status: target not yet established');print('measurement patch',sha(out/'measurement.patch'))

with (out/'script-hashes.tsv').open('w') as t:
 t.write('status\tpath\tsha256\n')
 for p in sorted((f/'bin').iterdir()):
  if p.is_file():t.write(f'Status: target not yet established\t{p.relative_to(f)}\t{sha(p)}\n')

with (out/'external-input-hashes.tsv').open('w') as t:
 t.write('status\tpath\tsha256\n')
 paths=[w/'devnet/PIN2_TRANSACTIONS.json',w/'f3/runs/4/sample.tsv',w/'out/PL-frz-a/artifacts/aspis_pool.so']+sorted((w/'f3/inputs/aspis').glob('*.json'))
 for p in paths:t.write(f'Status: target not yet established\t{p}\t{sha(p)}\n')
# Retain build-generated keys privately; only their public key bytes are inventoried.
with (out/'retained-key-public-inventory.tsv').open('w') as t:
 t.write('status\tpath\tpublic_key_hex\n')
 for p in sorted((f/'out').rglob('*keypair.json')):
  p.chmod(0o600); v=json.loads(p.read_text()); assert len(v)==64
  t.write(f'Status: target not yet established\t{p.relative_to(f)}\t{bytes(v[32:]).hex()}\n')

import lzma,base64
for d in sorted((f/'runs').iterdir()):
 p=d/'sbf/runs.json'
 if not p.exists():continue
 runs=json.loads(p.read_text())['runs']
 with lzma.open(out/(d.name+'-digest-records.tsv.xz'),'wt') as t:
  t.write('status\trun\trecord_index\ttag\tfields_hex\n')
  for r in runs:
   lines=r['instrumented'].get('verifier_lines',r['instrumented'].get('pool_lines')) or []
   for i,l in enumerate(lines):
    if not l.startswith('Program data: '):continue
    fs=[base64.b64decode(x) for x in l[14:].split(' ')]
    if fs[0] not in [b'F3D',b'F3P',b'F3N',b'F3S']:continue
    t.write('Status: target not yet established\t'+r['name']+'\t'+str(i)+'\t'+fs[0].decode()+'\t'+' '.join(x.hex() for x in fs[1:])+'\n')

for d in sorted((f/'out').iterdir()):
 if not d.is_dir():continue
 dest=out/'builds'/d.name;dest.mkdir(parents=True,exist_ok=True)
 for p in d.iterdir():
  if p.is_file() and p.suffix in ['.txt','.sha256','.size']:shutil.copy2(p,dest/p.name)
