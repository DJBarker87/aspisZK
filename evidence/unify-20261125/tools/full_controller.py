#!/usr/bin/env python3
"""Fresh rebuild recipe only; not used to repeat this pass's first walk."""
import csv,hashlib,json,os,pathlib,subprocess,time
w=pathlib.Path(os.environ['W']);start=time.monotonic()
table=lambda f:list(csv.DictReader((w/f).open(),delimiter='\t'))
by={r['module']:r for r in table('MANIFEST.tsv')};state={}
for r in by.values():assert hashlib.sha256((w/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean')).read_bytes()).hexdigest()==r['sha256']
def build(m,label):
 sha=hashlib.sha256((w/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean')).read_bytes()).hexdigest()
 prior=[(p,json.loads(p.read_text())) for p in (w/'receipts').glob('*/result.json')]
 same=[(p,r) for p,r in prior if r['target']==m and r['source_sha256']==sha]
 success=[x for x in same if x[1]['exit']==0]
 if success:p,r=success[-1]
 elif same:return 'failed'
 else:
  subprocess.run(['bash',str(w/'tools/full_target.sh'),m,label]);p=w/'receipts'/label/'result.json';assert p.exists();r=json.loads(p.read_text())
  while not (p.parent/'ACK').exists():time.sleep(.2)
  if m=='BinHonestStartFrames' and r['exit'] and any(x in (p.parent/'output').read_text(errors='replace').lower() for x in ['memory','killed','oom']):
   env=dict(os.environ,BIN_START_ONEOFF='approved');subprocess.run(['bash',str(w/'tools/full_target.sh'),m,'bin-start-frames-oneoff-1'],env=env)
   p=w/'receipts/bin-start-frames-oneoff-1/result.json';assert p.exists();r=json.loads(p.read_text())
 while not (p.parent/'ACK').exists():time.sleep(.2)
 return 'compiled' if r['exit']==0 else 'failed'
for item in table('ORDER.tsv'):
 m=item['module'];blocked=[d for d in by[m]['imports'].split(',') if d in by and state.get(d)!='compiled']
 state[m]='blocked' if blocked else build(m,'full-'+item['sequence'].zfill(5));(w/'STATE-full.json').write_text(json.dumps(state)+'\n')
audits={}
for audit,roots in [('UnifyHeadlineAudit',[r for r in table('ROOTS.tsv') if r['environment']!='certificate']),('UnifyCertificateAudit',table('ROOTS-cert.tsv'))]:
 audits[audit]='blocked' if any(state[r['module']]!='compiled' for r in roots) else build(audit,'full-audit-'+audit)
(w/'SUMMARY-full.json').write_text(json.dumps(dict(modules=len(by),compiled=sum(x=='compiled' for x in state.values()),failed=sum(x=='failed' for x in state.values()),blocked=sum(x=='blocked' for x in state.values()),wall_seconds=round(time.monotonic()-start,3),audits=audits))+'\n');(w/'DONE-full').write_text('complete\n')
