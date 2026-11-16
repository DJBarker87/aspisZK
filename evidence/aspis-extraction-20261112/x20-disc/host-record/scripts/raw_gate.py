#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import hashlib
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x20'
expected={('verifier','Funs'):'7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3',('verifier','Types'):'83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40',('pool','Funs'):'af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13',('pool','Types'):'dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35'}
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 raw=W/f'x7/runs/d634ff96a62/{prog}/aeneas/raw/{ns}'
 for m in ['TypesExternal','Types','FunsExternal','Funs']:
  p=raw/(m+('_Template' if m.endswith('External') else '')+'.lean');data=p.read_bytes();h=hashlib.sha256(data).hexdigest()
  assert data==(D/f'native/{prog}/src/{ns}/{m}.lean').read_bytes()
  if (prog,m) in expected:
   try:assert hashlib.sha256(data+b'X').hexdigest()==expected[prog,m]
   except AssertionError:print('raw plant REJECTED',prog,m)
   else:raise RuntimeError('plant accepted')
   assert h==expected[prog,m]
   assert data==(D/f'joint/src/{ns}/{m}.lean').read_bytes()
  print('raw PASS',prog,m,h)
