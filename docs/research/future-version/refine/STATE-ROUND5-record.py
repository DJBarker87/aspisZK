#!/usr/bin/env python3
"""Status: target not yet established. Hash and parse receipts; never run Lean."""
from pathlib import Path
import re,json,hashlib,gzip,copy
root=Path('docs/research/future-version');rec=root/'refine'
new=set((root/'lean/refine').glob('AspisState*5.lean'))
modules={p.relative_to(d).with_suffix('').as_posix().replace('/','.'):p for d in [root/'lean',root/'lean/refine'] for p in d.rglob('*.lean')}
seen=set()
def visit(p):
    if p in seen:return
    seen.add(p)
    for imp in re.findall(r'^import (\S+)',p.read_text(),re.M):
        if imp in modules:visit(modules[imp])
for p in new:visit(p)
known={}
for x in json.loads((rec/'P1-ACC-ROUND31-REUSE.json').read_text())['unchanged_sources']:
    if 'module' in x:known[(x['module'],x['source_sha256'])]=dict(receipt=x['receipt'],via='P1-ACC-ROUND31-REUSE.json')
for x in json.loads((rec/'STATE-ROUND4-REUSE.json').read_text())['reuse']:
    known[(x['module'],x['source_sha256'])]=dict(receipt=x['receipt'],via='STATE-ROUND4-REUSE.json')
for x in json.loads((rec/'RR-LEAN-ROUND41-REUSE.json').read_text())['unchanged_sources']:
    if x.get('status')=='MATCH':
        known.setdefault((Path(x['path']).stem,x['source_sha256']),dict(receipt=x,via='RR-LEAN-ROUND41-REUSE.json'))
for name in ['P1-ACC-ROUND30-COMPILES.json','P1-ACC-ROUND31-COMPILES.json']:
    for x in json.loads((rec/name).read_text()):
        if str(x.get('exit',x.get('receipt',{}).get('exit'))).strip()=='0':
            known[(x['module'].replace('/','.'),x['source_sha256'])]=dict(receipt=dict(record=name,attempt=x['attempt'],exit=0,source_revision=x['source_revision']))
# Preserve archived reuse chains as chains, rather than inventing exit-0 jobs.
for name in ['rebuild-x20/round5/replay-receipts.json.gz','rebuild-x20/round6/replay-receipts.json.gz','rebuild-x20/round7/replay-receipts.json.gz','rebuild-x20/round8/replay-receipts.json.gz']:
    for x in json.load(gzip.open(rec/name))['results']:
        if x.get('universe','bound')!='bound':continue
        key=(x['module'],x['source_sha256'])
        if key in known:continue
        if str(x.get('exit','')).strip()=='0' or x.get('status')=='reused':
            known[key]=dict(receipt={k:x[k] for k in ['attempt','exit','status','source_revision','reuse_kind','object_sha256','references'] if k in x},via=name)
rows=[];missing=[]
for p in sorted(seen-new):
    mod=next((m for m,f in modules.items() if f==p and not m.startswith('refine.')),None)
    h=hashlib.sha256(p.read_bytes()).hexdigest(); old=known.get((mod,h))
    if not old:missing.append(dict(file=str(p),module=mod,sha256=h));continue
    rows.append(dict(module=mod,file=str(p),sha256=h,**old,recompiled=False))
assert not missing,missing
(rec/'STATE-ROUND5-REUSE.json').write_text(json.dumps(dict(status='target not yet established',merged_target='ed2ec052a97',validation='Fresh hashes of repository lean-tree import closure compared to archived receipts/reuse chains; no unchanged compile; upstream evidence/library imports remain on historical chains.',reuse=rows,missing=missing),indent=2)+'\n')
compiles=json.loads((rec/'STATE-ROUND5-COMPILES.json').read_text())['attempts']
latest={}
for x in compiles:
    if x['exit']==0: latest[x['module']]=x

def validate(p,record):
    assert record['exit']==0
    assert hashlib.sha256(p.read_bytes()).hexdigest()==record['source_sha256']
    assert 'sorryAx' not in record['receipt_files']['stdout.log']
    assert 'error:' not in record['receipt_files']['stdout.log']
    assert 'error(' not in record['receipt_files']['stdout.log']
# Fire before applying the validator to real final sources/receipts.
first=sorted(new)[0]; record=latest[first.stem]
plants=[]
for name,mutate in [('bad-hash',lambda x:x.update(source_sha256='0'*64)),('sorry-axiom',lambda x:x['receipt_files'].update({'stdout.log':"depends on axioms: [sorryAx]"}))]:
    bad=copy.deepcopy(record);mutate(bad)
    try:validate(first,bad)
    except AssertionError:plants.append(dict(plant=name,rejected=True))
    else:raise AssertionError('validator failed to fire on '+name)
statements=['# STATE round 5 — recorded #check output\n\nStatus: target not yet established. No marker-preservation theorem is claimed.\n']
axioms=[]
for p in sorted(new):
    x=latest[p.stem];validate(p,x);out=x['receipt_files']['stdout.log']
    statements+=['\n## '+p.stem+' — '+x['attempt']+'\n\n```text\n'+out+'```\n']
    blocks=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",out,re.S)
    axioms.append(dict(module=p.stem,attempt=x['attempt'],source_sha256=x['source_sha256'],declarations=[dict(name=n,axioms=[v.strip() for v in a.split(',') if v.strip()]) for n,a in blocks],no_sorry=True))
(rec/'STATE-ROUND5-CHECKS.md').write_text(''.join(statements))
(rec/'STATE-ROUND5-AXIOMS.json').write_text(json.dumps(dict(status='target not yet established',plants=plants,modules=axioms),indent=2)+'\n')
print(json.dumps(dict(new_modules=len(new),reused_sources=len(rows),final_attempts=[x['attempt'] for x in latest.values()],plants=plants)))
