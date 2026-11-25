#!/usr/bin/env python3
"""Sequential fresh closure build; acknowledge committed receipts before proceeding."""
import csv,hashlib,json,os,pathlib,subprocess,time
w=pathlib.Path(os.environ['W']);rows=list(csv.DictReader((w/'MANIFEST.tsv').open(),delimiter='\t'));by={r['module']:r for r in rows}
order=[r['module'] for r in csv.DictReader((w/'ORDER.tsv').open(),delimiter='\t')]
for r in rows:
 assert hashlib.sha256((w/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean')).read_bytes()).hexdigest()==r['sha256'],r['module']
state={};start=time.monotonic()
# Probe is first; full headline audit is attempted only when its project imports exist.
for i,m in enumerate(['UnifyProbe']+order+['UnifyHeadlineAudit']):
 attempt=f'closure-{i:05d}';p=w/'receipts'/attempt
 deps=by[m]['imports'].split(',') if m in by else (order if m=='UnifyHeadlineAudit' else [])
 blocked=[d for d in deps if d in by and state.get(d)!='compiled']
 if blocked:state[m]='blocked'
 else:
  if not (p/'result.json').exists():
   if (w/'objects'/pathlib.Path(*m.split('.')).with_suffix('.olean')).exists():raise RuntimeError('unrecorded object '+m)
   subprocess.run(['bash',str(w/'tools/target.sh'),m,attempt])
  if not (p/'result.json').exists():raise RuntimeError('runner produced no receipt '+m)
  r=json.loads((p/'result.json').read_text());state[m]='compiled' if r['exit']==0 else 'failed'
  while not (p/'ACK').exists():time.sleep(1)
 (w/'STATE.json').write_text(json.dumps(state)+'\n')
 # Independent modules continue after every failure, including memory/time failures.
(w/'SUMMARY.json').write_text(json.dumps(dict(modules=len(rows),compiled=sum(state.get(m)=='compiled' for m in by),failed=sum(state.get(m)=='failed' for m in by),blocked=sum(state.get(m)=='blocked' for m in by),wall_seconds=round(time.monotonic()-start),probe=state['UnifyProbe'],audit=state['UnifyHeadlineAudit']))+'\n')
(w/'DONE').write_text('complete\n')
