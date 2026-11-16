#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import json
D=Path('/home/dombarker/project-offloads/future-version-20261111/x20')
rows=[json.loads(x) for x in (D/'exits.jsonl').read_text().splitlines()]
p=next(x for x in rows if x['label']=='joint-plant');r=next(x for x in rows if x['label']=='joint-real')
assert p['exit']!=0 and p['errors']>0
text=(D/'logs/joint-plant.log').read_text();assert 'x20_duplicate_global' in text and 'already contains' in text
print('G-joint native duplicate-global plant REJECTED: exit',p['exit'],'errors',p['errors'])
assert r['exit']==0 and r['errors']==0
s=(D/'joint/src/JointSmoke.lean').read_text();assert 'import AspisX1.Funs' in s and 'import AspisX2.Funs' in s
print('G-joint real PASS: imports AspisX1.Funs and AspisX2.Funs together, exit 0, errors 0')
