#!/usr/bin/env python3
"""Status: target not yet established. RuntimeAtomic6: named UNADOPTED hypothesis. Validate only."""
from pathlib import Path
import json,re,hashlib,copy
root=Path('docs/research/future-version'); rec=root/'refine'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
new={root/'lean/refine'/n for n in ['AspisStateOwnerEndpoint7.lean','AspisStateVerifierFold7.lean']}
cs=json.loads((rec/'STATE-ROUND7-COMPILES.json').read_text())['attempts']
latest={x['module']:x for x in cs if x['exit']==0}
def validate(p,x):
    assert x['exit']==0 and x['source_sha256']==sha(p)
    assert x['LEAN_PATH']==x['lean_path'] and x['LEAN_PATH'].startswith('/home/')
    assert '$' not in x['LEAN_PATH'] and 'recorded ' not in x['LEAN_PATH']
    assert x['LEAN_PATH'] in x['command'] and x['swaps']=='0'
    assert 'sorryAx' not in x['receipt_files']['stdout.log']
    assert not re.search(r'error(?:\(|:)',x['receipt_files']['stdout.log'])
first=sorted(new)[0]; good=latest[first.stem]; plants=[]
for name,mut in [('wrong-hash',lambda x:x.update(source_sha256='0'*64)),
 ('sorryAx',lambda x:x['receipt_files'].update({'stdout.log':'depends on axioms: [sorryAx]'})),
 ('nonliteral-LEAN_PATH',lambda x:x.update(LEAN_PATH='recorded lean_path_pool_bind.txt'))]:
    bad=copy.deepcopy(good);mut(bad)
    try:validate(first,bad)
    except AssertionError:plants.append(dict(plant=name,rejected=True))
    else:raise AssertionError(name)
status=dict(status='target not yet established',RuntimeAtomic6_status='named unadopted hypothesis with the owner; unused')
checks=['# STATE round 7 — compiler output\n\nStatus: target not yet established. RuntimeAtomic6 is a named **unadopted** hypothesis with the owner, unused here.\n\nThe all-handler marker-preservation theorem is not delivered.\n']
modules=[]
for p in sorted(new):
    x=latest[p.stem];validate(p,x);out=x['receipt_files']['stdout.log']
    checks+=['\n## '+p.stem+' — '+x['attempt']+'\n\n```text\n'+out+'```\n']
    decls=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",out,re.S)
    modules.append(dict(module=p.stem,source_sha256=sha(p),attempt=x['attempt'],declarations=[dict(name=n,axioms=[a.strip() for a in ax.split(',') if a.strip()]) for n,ax in decls]))
allowed={a for m in json.loads((rec/'STATE-ROUND6-AXIOMS.json').read_text())['modules'] for d in m['declarations'] for a in d['axioms']}
old32=json.loads((rec/'P1-ACC-ROUND32-EXTERNALS.json').read_text())['theorem_axioms']
allowed|={a for ax in old32.values() for a in ax}
used={a for m in modules for d in m['declarations'] for a in d['axioms']}
canon=lambda a:a.removeprefix('AspisX2.')
assert {canon(a) for a in used}<={canon(a) for a in allowed}, sorted({canon(a) for a in used}-{canon(a) for a in allowed})
(rec/'STATE-ROUND7-CHECKS.md').write_text(''.join(checks))
(rec/'STATE-ROUND7-AXIOMS.json').write_text(json.dumps(dict(**status,plants=plants,modules=modules,new_axioms=[],comparison='All names occur in STATE-ROUND6-AXIOMS or P1-ACC-ROUND32-EXTERNALS after optional AspisX2 qualification. No external discharge.'),indent=2)+'\n')
mods={p.relative_to(d).with_suffix('').as_posix().replace('/','.'):p for d in [root/'lean',root/'lean/refine'] for p in d.rglob('*.lean')}
seen=set()
def visit(p):
    if p in seen:return
    seen.add(p)
    for imp in re.findall(r'^import (\S+)',p.read_text(),re.M):
        if imp in mods:visit(mods[imp])
for p in new:visit(p)
known={}
for record,key in [('STATE-ROUND6-REUSE.json','reuse'),('P1-ACC-ROUND32-REUSE.json','unchanged_sources')]:
    for x in json.loads((rec/record).read_text())[key]:
        known[((x['module'] if 'module' in x else Path(x['file']).relative_to(root/'lean/refine').with_suffix('').as_posix().replace('/','.')),x.get('source_sha256',x.get('sha256')))]=dict(receipt=x['receipt'],via=record)
for record in ['STATE-ROUND6-COMPILES.json','P1-ACC-ROUND32-COMPILES.json']:
    entries=json.loads((rec/record).read_text());entries=entries if isinstance(entries,list) else entries['attempts']
    for x in entries:
        if str(x['exit'])=='0':known[(x['module'],x['source_sha256'])]=dict(receipt=dict(record=record,attempt=x['attempt'],exit=0,source_revision=x['source_revision']))
reuse=[];missing=[]
for p in sorted(seen-new):
    m=next(m for m,f in mods.items() if f==p and not m.startswith('refine.'))
    k=known.get((m,sha(p)))
    if not k:missing.append(str(p));continue
    reuse.append(dict(file=str(p),module=m,source_sha256=sha(p),recompiled=False,**k))
assert not missing,missing
(rec/'STATE-ROUND7-REUSE.json').write_text(json.dumps(dict(**status,merged_target='2f34b5c9e57',reuse=reuse,missing=missing,object_copy=dict(module='AspisMarkerEntryOwner32',source_sha256='f2742b4e2e70f32c59e83336d17ca612e2f3963f6735663d769ee41f5943359e',receipt='P1-ACC-r32-owner-3',from_path='/home/dombarker/project-offloads/future-version-20261111/p0/acc/objs-x20/AspisMarkerEntryOwner32.olean.new',to_path='/home/dombarker/project-offloads/future-version-20261111/state-1/out/AspisMarkerEntryOwner32.olean',olean_sha256='184fc079d0e04437b238c21647864a6ea4194a4415d625876a80139e532d0030',recompiled=False),validation='Fresh local source hashes against unchanged receipts; existing X20 objects. No full replay.'),indent=2)+'\n')
(rec/'STATE-ROUND7-LANDING.json').write_text(json.dumps(dict(**status,branch='aspis/state-20261117',merged_future_version='2f34b5c9e57',requested_marker_preservation_delivered=False,source_marker_mutation_witness=False,completed=['Actual computed verifier suffix preserves the entire physical account state','Exact previous-root endpoint owner transport iff','Conditional previous-root interface satisfier retaining byte and write rows and exposing owner metadata mismatch'],modules=[dict(file=str(p),sha256=sha(p),attempt=latest[p.stem]['attempt']) for p in sorted(new)],remaining=['Physical entry-owner observation/reconstruction','Source-derived System/token/WRITE exclusion and checked predecessor bounds for every handler','Complete actual-log fold and successful-root marker theorem'],report='STATE-ROUND7-STATEMENTS.md',out_of_scope=['MARKER-SIZE for the new marker (P1-ACC round 33)','sequence induction','NULLIFIER composition']),indent=2)+'\n')
print(json.dumps(dict(new_modules=len(new),reused_sources=len(reuse),axiom_names=len(used),plants=plants)))
