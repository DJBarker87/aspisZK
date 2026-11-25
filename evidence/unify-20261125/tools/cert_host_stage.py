#!/usr/bin/env python3
"""Map the source-only git archive into the extension's one logical root."""
import csv,hashlib,os,pathlib,shutil
w=pathlib.Path(os.environ['W']);repo=w/'repo';e=repo/'evidence/unify-20261125'
assert (pathlib.Path(os.environ['BASE_OBJECTS']).parent/'DONE-bin-resume').exists()
for d in ['src','objects','receipts','tools']:(w/d).mkdir()
for name in ['MANIFEST-cert.tsv','MANIFEST-cert-prereqs.tsv']:
 for r in csv.DictReader((e/name).open(),delimiter='\t'):
  b=(repo/r['source_path']).read_bytes();assert hashlib.sha256(b).hexdigest()==r['sha256'],r['module']
  p=w/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
for p in (e/'lean').glob('UnifyCert*.lean'):shutil.copyfile(p,w/'src'/p.name)
for p in (e/'tools').iterdir():
 if p.suffix in ['.py','.sh']:shutil.copyfile(p,w/'tools'/p.name)
for name in ['MANIFEST-cert.tsv','MANIFEST-cert-prereqs.tsv','ORDER-cert.tsv','ROOTS-cert.tsv','VALIDATION-cert.json']:shutil.copyfile(e/name,w/name)
(w/'SOURCE_REVISION').write_text(os.environ['CERT_REVISION']+'\n')
print('source archive mapped; 236 certificate modules plus selected prerequisites; first objects referenced')
