#!/usr/bin/env python3
"""Status: target not yet established. Record raw hashes and enforce unchanged Pool raw bytes."""
import hashlib,json,sys
from pathlib import Path
run,out=map(Path,sys.argv[1:])
pins={'Funs.lean':'af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13','Types.lean':'dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35'}
def check(values):assert values==pins,values
plant=dict(pins);plant['Funs.lean']='0'*64
try:check(plant)
except AssertionError:print('changed-Pool-raw-hash plant: rejected')
else:raise AssertionError('Pool hash plant escaped')
rows={}
for program,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 rows[program]={name:hashlib.sha256((run/program/'aeneas/raw'/ns/name).read_bytes()).hexdigest() for name in pins}
check(rows['pool'])
result=dict(status='Status: target not yet established',raw_sha256=rows)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
