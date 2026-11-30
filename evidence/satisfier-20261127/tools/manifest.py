#!/usr/bin/env python3
"""Manifest new modules only after successful, byte-matching host compiles."""
import csv,hashlib,pathlib,re
E=pathlib.Path(__file__).resolve().parents[1]
root=E.parents[1]
ledger=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
rows=[]
for p in sorted((E/'lean').glob('*.lean')):
 digest=hashlib.sha256(p.read_bytes()).hexdigest()
 rel=str(p.relative_to(root))
 hits=[r for r in ledger if r['target']==rel and r['exit']=='0' and r['source_sha256']==digest]
 if not hits:raise RuntimeError('no matching successful receipt: '+rel)
 imports=','.join(re.findall(r'^import\s+(\S+)',p.read_text(),re.M))
 rows.append((p.stem,'privacy-only',rel,hits[-1]['source_revision'],digest,imports))
# Dependency order among the new modules.
by={r[0]:r for r in rows};done=set();ordered=[]
def walk(n):
 if n in done:return
 for m in by[n][-1].split(','):
  if m in by:walk(m)
 done.add(n);ordered.append(by[n])
for n in by:walk(n)
with (E/'MANIFEST-ADD-SAT-66.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','rule','source_path','commit','sha256','imports'));w.writerows(ordered)
print('Manifest:',len(ordered),'new modules; all source hashes match successful compiles')
