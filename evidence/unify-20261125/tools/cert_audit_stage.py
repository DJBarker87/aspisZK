#!/usr/bin/env python3
"""Stage the committed audit-only correction with before/after hash checks."""
import csv,hashlib,os,pathlib,shutil
w=pathlib.Path(os.environ['W']);repo=w/'audit-fix-repo';e=repo/'evidence/unify-20261125'
assert (w/'DONE-cert').exists() and not (w/'INITIAL_SOURCE_REVISION').exists()
for r in csv.DictReader((e/'AUDIT-REPAIRS-cert.tsv').open(),delimiter='\t'):
 b=(repo/r['file']).read_bytes();dest=w/'src'/(r['module']+'.lean')
 assert hashlib.sha256(b).hexdigest()==r['new_sha256'],r['module']
 assert hashlib.sha256(dest.read_bytes()).hexdigest()==r['old_sha256'],r['module']
 dest.write_bytes(b)
for name in ['cert_audit_repair.sh','cert_metadata.py']:
 shutil.copyfile(e/'tools'/name,w/'tools'/name)
shutil.copyfile(w/'SOURCE_REVISION',w/'INITIAL_SOURCE_REVISION')
(w/'SOURCE_REVISION').write_text(os.environ['AUDIT_REVISION']+'\n')
print('10 audit wrapper hashes checked; original controller revision retained')
