#!/usr/bin/env python3
"""Status: target not yet established. Validate evidence; never run Lean."""
from pathlib import Path
import json,re,hashlib,copy
root=Path('docs/research/future-version'); rec=root/'refine'
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
new=set((root/'lean/refine').glob('AspisState*6.lean'))
compiles=json.loads((rec/'STATE-ROUND6-COMPILES.json').read_text())['attempts']
latest={x['module']:x for x in compiles if x['exit']==0}
def validate(p,x):
    assert x['exit']==0 and x['source_sha256']==sha(p)
    assert x['LEAN_PATH']==x['lean_path'] and x['LEAN_PATH'].startswith('/home/')
    assert 'recorded ' not in x['LEAN_PATH'] and '$' not in x['LEAN_PATH']
    assert x['LEAN_PATH'] in x['command']
    assert 'sorryAx' not in x['receipt_files']['stdout.log']
    assert not re.search(r'error(?:\(|:)',x['receipt_files']['stdout.log'])
    assert x['swaps']=='0'
first=sorted(new)[0]; good=latest[first.stem]
plants=[]
for name,mutate in [
  ('wrong-source-hash',lambda x:x.update(source_sha256='0'*64)),
  ('sorry-axiom',lambda x:x['receipt_files'].update({'stdout.log':'depends on axioms: [sorryAx]'})),
  ('nonliteral-LEAN_PATH',lambda x:x.update(LEAN_PATH='recorded lean_path_pool_bind.txt'))]:
    bad=copy.deepcopy(good);mutate(bad)
    try:validate(first,bad)
    except AssertionError:plants.append(dict(plant=name,rejected=True))
    else:raise AssertionError(name)
checks=['# STATE round 6 — compiler output\n\nStatus: target not yet established.\n\nNo committed-success marker-preservation theorem is claimed.\n']
inventories=[]
for p in sorted(new):
    x=latest[p.stem];validate(p,x);out=x['receipt_files']['stdout.log']
    checks+=['\n## '+p.stem+' — '+x['attempt']+'\n\n```text\n'+out+'```\n']
    blocks=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",out,re.S)
    inventories.append(dict(module=p.stem,source_sha256=sha(p),attempt=x['attempt'],
      declarations=[dict(name=n,axioms=[a.strip() for a in ax.split(',') if a.strip()]) for n,ax in blocks]))
# Check the new inventories against the already recorded round-5 imported inventories.
old=json.loads((rec/'STATE-ROUND5-AXIOMS.json').read_text())
allowed={a for m in old['modules'] for d in m['declarations'] for a in d['axioms']}
used={a for m in inventories for d in m['declarations'] for a in d['axioms']}
canonical=lambda name: name.removeprefix('AspisX2.')
assert {canonical(a) for a in used} <= {canonical(a) for a in allowed}, sorted({canonical(a) for a in used}-{canonical(a) for a in allowed})
(rec/'STATE-ROUND6-CHECKS.md').write_text(''.join(checks))
(rec/'STATE-ROUND6-AXIOMS.json').write_text(json.dumps(dict(status='target not yet established',
  plants=plants,modules=inventories,new_axioms=[],comparison='Every final inventory name occurs in STATE-ROUND5-AXIOMS.json after removing only the optional printed AspisX2. namespace prefix. This reuses its pinned-external classification; no external-discharge claim.'),indent=2)+'\n')
modules={p.relative_to(d).with_suffix('').as_posix().replace('/','.'):p for d in [root/'lean',root/'lean/refine'] for p in d.rglob('*.lean')}
seen=set()
def visit(p):
    if p in seen:return
    seen.add(p)
    for imp in re.findall(r'^import (\S+)',p.read_text(),re.M):
        if imp in modules:visit(modules[imp])
for p in new:visit(p)
known={}
for x in json.loads((rec/'STATE-ROUND5-REUSE.json').read_text())['reuse']:
    known[(x['module'],x['sha256'])]=dict(receipt=x['receipt'],via='STATE-ROUND5-REUSE.json')
for x in json.loads((rec/'STATE-ROUND5-COMPILES.json').read_text())['attempts']:
    if x['exit']==0:
        known[(x['module'],x['source_sha256'])]=dict(receipt=dict(record='STATE-ROUND5-COMPILES.json',attempt=x['attempt'],exit=0,source_revision=x['source_revision']))
for x in json.loads((rec/'STATE-ROUND1-COMPILES.json').read_text())['final_files']:
    if x['exit']==0:
        known[(Path(x['path']).stem,x['sha256'])]=dict(receipt=dict(record='STATE-ROUND1-COMPILES.json',attempt=x['attempt'],exit=0,olean_sha256=x['olean_sha256']))
reuse=[];missing=[]
for p in sorted(seen-new):
    m=next(m for m,f in modules.items() if f==p and not m.startswith('refine.'))
    old=known.get((m,sha(p)))
    if not old:missing.append(str(p));continue
    reuse.append(dict(file=str(p),module=m,source_sha256=sha(p),recompiled=False,**old))
assert not missing,missing
(rec/'STATE-ROUND6-REUSE.json').write_text(json.dumps(dict(status='target not yet established',
  merged_target='257e263edca',validation='Fresh local source hashes of the repository Lean import closure compared with round-5 receipts and archived reuse chains. No unchanged module recompiled; upstream emission/library objects remain on their existing X20 chains.',reuse=reuse,missing=missing),indent=2)+'\n')
(rec/'STATE-ROUND6-LANDING.json').write_text(json.dumps(dict(status='target not yet established',
  branch='aspis/state-20261117',merged_future_version='257e263edca',
  requested_marker_preservation_delivered=False,
  completed=['RuntimeFaithfulPool6 and RuntimeAtomic6 as named hypotheses of the adopted runtime class',
    'Exact terminal formula equality plus emitted processor ASQ8 route transport',
    'Every account owner, length and data unchanged after a failed transaction under RuntimeAtomic6',
    'Common fresh-PDA planner exclusion of Pool-owned nonzero accounts',
    'Structural joint formula satisfier and individual endpoint violators'],
  modules=[dict(file=str(p),sha256=sha(p),attempt=latest[p.stem]['attempt']) for p in sorted(new)],
  report='STATE-ROUND6-STATEMENTS.md',out_of_scope=['MARKER-SIZE (P1-ACC round 32)','sequence induction','NULLIFIER composition']),indent=2)+'\n')
print(json.dumps(dict(final_modules=len(new),reused_sources=len(reuse),attempts=len(compiles),axiom_names=len(used),plants=plants)))
