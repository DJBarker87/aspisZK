#!/usr/bin/env python3
"""Validate committed source hashes and produce the short ledger and added manifest."""
import csv,hashlib,json,pathlib,re,subprocess,sys
E=pathlib.Path('evidence/qpcorollary-20261127'); j=json.load(sys.stdin)
for r in j['ledger']:
 r['source_revision']={'pass004':'5fae2588c8c','binding01':'c0871fa6583'}.get(r['source_revision'],r['source_revision'])
 r['source_revision']=subprocess.check_output(['git','rev-parse',r['source_revision']],text=True).strip()
 data=subprocess.check_output(['git','show',r['source_revision']+':'+r['target']])
 assert hashlib.sha256(data).hexdigest()==r['source_sha256'],r['run']
def write(name,fields,rows):
 with (E/name).open('w') as f:
  w=csv.DictWriter(f,fieldnames=fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
write('LEDGER.tsv',['run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'],j['ledger'])
write('AUDIT-66.tsv',['run','theorem','axioms'],j['audits'])
latest={}
for r in j['ledger']:
 if r['exit']=='0' and '/QPC' in r['target']:latest[pathlib.Path(r['target']).stem]=r
manifest=[]
for m,r in latest.items():
 if m=='QPCAudit':continue
 b=pathlib.Path(r['target']).read_bytes();assert hashlib.sha256(b).hexdigest()==r['source_sha256']
 manifest.append(dict(module=m,rule='privacy-only',source_path=r['target'],commit=r['source_revision'],sha256=r['source_sha256'],imports=','.join(re.findall(r'^import (\S+)',b.decode(),re.M))))
write('MANIFEST-ADD-QPC-66.tsv',['module','rule','source_path','commit','sha256','imports'],manifest)
print('Lean invocations:',len(j['ledger']),'compiled added modules:',len(manifest))
