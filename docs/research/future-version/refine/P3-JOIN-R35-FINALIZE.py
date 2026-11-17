"""Select exact final-source receipts and audit the single imported axioms run.
Run locally after copying r35-compiles.json to P3-JOIN-R35-COMPILES.json.
"""
from pathlib import Path
import json,hashlib,re,sys
root=Path('docs/research/future-version');rec=root/'refine'
rows=json.loads((rec/'P3-JOIN-R35-COMPILES.json').read_text())
mods=json.loads((rec/'P3-JOIN-R35-MODULES.json').read_text())
final=[];missing=[]
for n in mods:
 p=root/'lean/refine'/(n+'.lean');sha=hashlib.sha256(p.read_bytes()).hexdigest()
 good=[r for r in rows if Path(r['target']).stem==n and r['sha256']==sha and r['exit']==0 and 'sorryAx' not in json.dumps(r) and '/p0/parse/objs-x20:' in r.get('LEAN_PATH','') and '/x6/objs' not in r.get('LEAN_PATH','')]
 if not good:missing.append(n);continue
 r=good[-1]
 final.append(dict(module=n,sha256=sha,successful_attempt=r['attempt'],exit=0,LEAN_PATH=r['LEAN_PATH']))
if missing:print('Missing final source receipts:',missing);raise SystemExit(1)
audit=next(r for r in reversed(rows) if Path(r['target']).stem=='AspisPinnedRound35Audit' and r['exit']==0)
output=audit['receipt_files']['stdout.log']
allowed={'propext','Classical.choice','Quot.sound'};audits=[];bad=[]
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",output,re.S):
 axioms=[x.strip() for x in (m[3] or '').replace('\n',' ').split(',') if x.strip()]
 entry=dict(theorem=m[1],axioms=axioms)
 audits.append(entry)
 if set(axioms)-allowed:bad.append(entry)
expected=json.loads((rec/'P3-JOIN-R35-STATEMENTS.json').read_text())
assert {e['name'] for e in expected}=={a['theorem'] for a in audits},'Audit declaration set mismatch'
assert not bad,bad
assert 'sorryAx' not in output and 'ofReduceBool' not in output
(rec/'P3-JOIN-R35-FINAL.json').write_text(json.dumps(dict(source_revision='source-bearing commit recorded after commit',source_identity='Final-source hashes compiled after merging future-version in fresh p0/parse/objs-x20; see each receipt for source revision and full X20 path',final=final),indent=2)+'\n')
(rec/'P3-JOIN-R35-AXIOMS.json').write_text(json.dumps(dict(attempt=audit['attempt'],allowed=sorted(allowed),audits=audits,unexpected=bad),indent=2)+'\n')
print(len(final),'final-source modules;',len(audits),'clean theorem audits')
