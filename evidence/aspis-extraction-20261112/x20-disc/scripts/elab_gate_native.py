#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import json
D=Path('/home/dombarker/project-offloads/future-version-20261111/x20')
rows=[json.loads(x) for x in (D/'exits.jsonl').read_text().splitlines()]
def gate(rs):assert all(r['exit']==0 and r['errors']==0 for r in rs)
p=next(r for r in rows if r['label']=='elab-plant-native')
assert p['exit']!=0 and p['errors']>0
try:gate([p])
except AssertionError:print('G-elab native plant REJECTED: exit',p['exit'],'errors',p['errors'])
else:raise RuntimeError('plant accepted')
real=[r for r in rows if r['label'].startswith(('lib-','verifier-','pool-','joint-')) and r['expect']==0]
assert len(real)==22,len(real)
gate(real);print('G-elab real PASS: 3 library + 8 raw program + 10 packaged/shared + 1 smoke =',len(real),'module runs, all exit 0, errors 0')
