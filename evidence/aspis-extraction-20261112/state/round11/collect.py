#!/usr/bin/env python3
"""Status: target not yet established. Check receipts, never replay Lean."""
from pathlib import Path
import hashlib,json,re,copy,subprocess
base=Path('docs/research/future-version');rec=base/'refine';src=base/'lean/refine'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rows=json.loads((rec/'STATE-ROUND11-COMPILES.json').read_text())
prior=json.loads((rec/'STATE-REKEY-X21-20261117/AXIOMS.json').read_text())
allowed=set(prior['logical_axioms']) | {r['axiom'] for r in prior['external_axioms']}
# Existing historical records allow qualification differences in opaque shared types.
canon=lambda n:n.removeprefix('AspisX2.')
allowed={canon(n) for n in allowed}
final=[]
for p in sorted(src.glob('AspisState*11.lean')):
 r=next(r for r in reversed(rows) if r['module']==p.stem and r['source_sha256']==sha(p))
 final.append((p,r))
def validate(p,r):
 assert r['exit']==0 and int(r['receipt']['exit'])==0
 assert r['source_sha256']==sha(p)
 lp=r['LEAN_PATH'];assert '$' not in lp and 'rebuild-x20' not in lp.lower()
 assert lp in r['command']
 assert lp.split(':')[:3]==['/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21','/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21','/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out']
 out=r['receipt']['stdout.log'];assert not re.search(r'error(?:\(|:)',out) and 'sorryAx' not in out
 assert 'memory.max 8589934592' in r['receipt']['limits.txt'] and 'memory.swap.max 0' in r['receipt']['limits.txt']
 assert re.search(r'Swaps:\s+0',r['receipt']['time.log'])
 inv=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",out,re.S)
 assert inv
 names={a.strip() for _,aa in inv for a in aa.split(',')}
 assert {canon(a) for a in names} <= allowed,sorted({canon(a) for a in names}-allowed)
 return [dict(name=n,axioms=[a.strip() for a in aa.split(',')]) for n,aa in inv]
plants=[]
p,r=final[0]
for name,change in [('wrong-hash',lambda r:r.update(source_sha256='0'*64)),('nonzero-exit',lambda r:r.update(exit=1)),('nonliteral-path',lambda r:r.update(LEAN_PATH='recorded lean_path_pool_bind.txt')),('sorryAx',lambda r:r['receipt'].update({'stdout.log':'sorryAx'})),('unknown-axiom',lambda r:r['receipt'].update({'stdout.log':r['receipt']['stdout.log'].replace('[propext,','[unexpectedAxiom,')}))]:
 bad=copy.deepcopy(r);change(bad)
 try:validate(p,bad)
 except AssertionError:plants.append(dict(plant=name,rejected=True))
 else:raise AssertionError(name)
audit=[];checks=['# STATE round 11 — exact successful compiler output\n\nStatus: target not yet established. These are partial results, not the all-handler or double-spend theorem.\n']
for p,r in final:
 audit.append(dict(module=p.stem,source_sha256=sha(p),attempt=r['attempt'],declarations=validate(p,r)))
 checks.append('\n## '+p.stem+'\n\nAttempt: `'+r['attempt']+'`.\n\n```text\n'+r['receipt']['stdout.log']+'```\n')
(rec/'STATE-ROUND11-CHECKS.md').write_text(''.join(checks))
(rec/'STATE-ROUND11-AXIOMS.json').write_text(json.dumps(dict(status='target not yet established',comparison='Subset of existing STATE X21 external inventory, modulo AspisX2 qualification; no external discharge.',new_axioms=[],modules=audit,plants=plants),indent=2)+'\n')
# Each reused direct STATE object already has a clean X21 source/object receipt.
old=json.loads((rec/'STATE-REKEY-X21-20261117/RESULTS.json').read_text())
old={r['module']:r for r in old if r.get('result')=='PASSED'}
reused={}
for p,r in final:
 for m in re.findall(r'^import ([\w.]+)',p.read_text(),re.M):
  if m.startswith('AspisState') and not m.endswith('11'):
   o=old[m];assert sha(src/(m+'.lean'))==o['source_sha256']
   reused[m]={k:o[k] for k in ['attempt','source_sha256','object_sha256']}
   reused[m]['receipt']='STATE-REKEY-X21-20261117/RESULTS.json'
# Freshly hash only the selected direct cached objects, not a Lean replay.
remote_script='''from pathlib import Path
import json,hashlib
W=Path('/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21')
modules=MODULES
print(json.dumps({m:hashlib.sha256((W/(m+'.olean')).read_bytes()).hexdigest() for m in modules}))
'''.replace('MODULES',repr(list(reused)))
x=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=remote_script,text=True,capture_output=True,check=True)
for m,h in json.loads(x.stdout).items():assert h==reused[m]['object_sha256']
(rec/'STATE-ROUND11-REUSE.json').write_text(json.dumps(dict(status='target not yet established',direct_STATE_imports=reused,entry_owner=json.loads((rec/'STATE-ROUND11-ENTRY-REUSE.json').read_text()),transitive_records=['STATE-REKEY-X21-20261117/PREFLIGHT.json','STATE-REKEY-X21-20261117/FINAL.json','STATE-REKEY-X21-20261117/round2/FINAL.json','REKEY-X21-20261117-round6/REUSED-STATE.json'],no_unchanged_Lean_compiled=True),indent=2)+'\n')
print(json.dumps(dict(final_modules=len(final),attempts=len(rows),plants=plants,new_axioms=[])))
