#!/usr/bin/env python3
"""One extension-only walk, immutable receipts, commit-before-ACK barriers."""
import csv,hashlib,json,os,pathlib,subprocess,time
w=pathlib.Path(os.environ['W']);base=pathlib.Path(os.environ['BASE_OBJECTS']);start=time.monotonic()
def table(f):return list(csv.DictReader((w/f).open(),delimiter='\t'))
rows=table('MANIFEST-cert.tsv')+table('MANIFEST-cert-prereqs.tsv');by={r['module']:r for r in rows};order=table('ORDER-cert.tsv');state={}
for r in rows:
 assert hashlib.sha256((w/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean')).read_bytes()).hexdigest()==r['sha256'],r['module']
 assert not (base/pathlib.Path(*r['module'].split('.')).with_suffix('.olean')).exists(),('first-walk overlap forbidden',r['module'])
def build(m,label):
 src=w/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean');sha=hashlib.sha256(src.read_bytes()).hexdigest()
 prior=[(p,json.loads(p.read_text())) for p in (w/'receipts').glob('*/result.json')]
 same=[(p,r) for p,r in prior if r['target']==m and r['source_sha256']==sha]
 if same:
  p,r=same[-1]
 else:
  result=subprocess.run(['bash',str(w/'tools/cert_target.sh'),m,label])
  p=w/'receipts'/label/'result.json'
  if not p.exists():
   (w/'PAUSE-REASON').write_text(f'{m}: runner exit {result.returncode} before receipt; inspect disk/admission, do not retry a completed call\n')
   raise RuntimeError(('runner without receipt',m,result.returncode))
  r=json.loads(p.read_text())
 while not (p.parent/'ACK').exists():time.sleep(.2)
 if r['exit']==0:assert (w/'objects'/pathlib.Path(*m.split('.')).with_suffix('.olean')).exists()
 return 'compiled' if r['exit']==0 else 'failed'
for r in order:
 m=r['module'];blocked=[d for d in by[m]['imports'].split(',') if d in by and state.get(d)!='compiled']
 state[m]='blocked' if blocked else build(m,'cert-'+r['sequence'].zfill(4))
 (w/'STATE-cert.json').write_text(json.dumps(state)+'\n')
roots=table('ROOTS-cert.tsv');audits={}
if all(state[r['module']]=='compiled' for r in roots):
 audits['UnifyCertificateAudit']=build('UnifyCertificateAudit','cert-audit')
if audits.get('UnifyCertificateAudit')!='compiled':
 for m in dict.fromkeys(r['module'] for r in roots):
  audit='UnifyCertAudit_'+m
  audits[audit]='blocked' if state[m]!='compiled' else build(audit,'cert-audit-'+m)
summary=dict(modules=236,compiled=sum(state[r['module']]=='compiled' for r in table('MANIFEST-cert.tsv')),failed=sum(state[r['module']]=='failed' for r in table('MANIFEST-cert.tsv')),blocked=sum(state[r['module']]=='blocked' for r in table('MANIFEST-cert.tsv')),prerequisites={m:state[m] for m in by if m not in {r['module'] for r in table('MANIFEST-cert.tsv')}},wall_seconds=round(time.monotonic()-start,3),audits=audits)
(w/'SUMMARY-cert.json').write_text(json.dumps(summary)+'\n');(w/'DONE-cert').write_text('complete\n')
