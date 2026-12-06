#!/usr/bin/env python3
"""Record new-module bindings and validate the compiled-success source hashes."""
import csv, hashlib, pathlib, re, subprocess
E=pathlib.Path('evidence/clean-20261126')
revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
ledger=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
rows=[]
for row in csv.DictReader((E/'CLOSURE-CLEAN-66.tsv').open(),delimiter='\t'):
 p=pathlib.Path(row['source_path'])
 if p.parent!=E/'lean': continue
 digest=hashlib.sha256(p.read_bytes()).hexdigest()
 hits=[r for r in ledger if r['target']==str(p) and r['exit']=='0' and r['source_sha256']==digest]
 if not hits: raise ValueError('no successful matching source receipt: '+p.name)
 imports=','.join(re.findall(r'^import\s+(\S+)',p.read_text(),re.M))
 rows.append((p.stem,'privacy-only',str(p),hits[-1]['source_revision'],digest,imports))
with (E/'MANIFEST-ADD-CLEAN-66.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','rule','source_path','commit','sha256','imports'));w.writerows(rows)
print(f'manifest: {len(rows)} modules; {len(rows)} source hashes match successful compiles')
