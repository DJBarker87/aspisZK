#!/usr/bin/env python3
"""Finish only missing targets; reuse this lane's committed accepted objects."""
import csv,hashlib,json,os,pathlib,re,subprocess,time
w=pathlib.Path(os.environ['W']);label=os.environ['RESUME_LABEL']
assert re.fullmatch(r'[A-Za-z0-9_-]+',label)
assert (w/'DONE').exists(),'the original controller must finish first'
assert not (w/('DONE-'+label)).exists(),'completed continuation is immutable'
rows=list(csv.DictReader((w/'MANIFEST.tsv').open(),delimiter='\t'));by={r['module']:r for r in rows}
order=[r['module'] for r in csv.DictReader((w/'ORDER.tsv').open(),delimiter='\t')]
roots=list(dict.fromkeys(r['module'] for r in csv.DictReader((w/'ROOTS.tsv').open(),delimiter='\t')))
for r in rows:
 assert hashlib.sha256((w/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean')).read_bytes()).hexdigest()==r['sha256'],r['module']
known=[(p,json.loads(p.read_text())) for p in (w/'receipts').glob('*/result.json')]
state={};start=time.monotonic()
def accept_or_build(m,attempt):
 src=w/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean');sha=hashlib.sha256(src.read_bytes()).hexdigest()
 prior=[(p,r) for p,r in known if r['target']==m and r['source_sha256']==sha]
 successes=[(p,r) for p,r in prior if r['exit']==0]
 if successes:
  p,r=successes[-1]
  while not (p.parent/'ACK').exists():time.sleep(0.2)
  assert (w/'objects'/pathlib.Path(*m.split('.')).with_suffix('.olean')).exists(),('accepted object unavailable',m)
  return 'compiled'
 if prior:return 'failed'  # An unchanged failed source is never retried.
 subprocess.run(['bash',str(w/'tools/target.sh'),m,attempt])
 p=w/'receipts'/attempt
 assert (p/'result.json').exists(),('runner produced no receipt',m)
 r=json.loads((p/'result.json').read_text());known.append((p/'result.json',r))
 while not (p/'ACK').exists():time.sleep(0.2)
 return 'compiled' if r['exit']==0 else 'failed'
for i,m in enumerate(order):
 blocked=[d for d in by[m]['imports'].split(',') if d in by and state.get(d)!='compiled']
 state[m]='blocked' if blocked else accept_or_build(m,f'{label}-{i+1:05d}')
 (w/('STATE-'+label+'.json')).write_text(json.dumps(state)+'\n')
audits={}
if all(state[m]=='compiled' for m in by):
 audits['UnifyHeadlineAudit']=accept_or_build('UnifyHeadlineAudit',label+'-union-audit')
if audits.get('UnifyHeadlineAudit')!='compiled':
 for m in roots:
  target='UnifyAudit_'+m.replace('.','_')
  audits[target]='blocked' if state[m]!='compiled' else accept_or_build(target,label+'-audit-'+m.replace('.','_'))
summary=dict(modules=len(rows),compiled=sum(state[m]=='compiled' for m in by),failed=sum(state[m]=='failed' for m in by),blocked=sum(state[m]=='blocked' for m in by),wall_seconds=round(time.monotonic()-start,3),audits=audits)
(w/('SUMMARY-'+label+'.json')).write_text(json.dumps(summary)+'\n')
(w/('DONE-'+label)).write_text('complete\n')
