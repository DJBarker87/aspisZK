#!/usr/bin/env python3
"""Prevent duplicate attempts; permit only the exact lead-ruling replacements."""
import hashlib,json,os,pathlib,sys
w=pathlib.Path(os.environ['W']);m,attempt=sys.argv[1:]
sha=hashlib.sha256((w/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean')).read_bytes()).hexdigest()
prior=[json.loads(p.read_text()) for p in (w/'receipts').glob('*/result.json')]
same=[r for r in prior if r['target']==m and r['source_sha256']==sha]
assert not any(r['exit']==0 for r in same),('already accepted',m)
if same:
 allowed={'emission-runner-match-1':('ProverAspis.Funs','closure-00175'),
          'geometry-runner-match-1':('R1Line18Geometry','closure-00402')}
 if attempt in allowed:
  target,old=allowed[attempt]
  assert m==target and len(same)==1 and same[0]['run']==old
 elif attempt=='bin-start-frames-oneoff-1':
  assert m=='BinHonestStartFrames' and len(same)==1
  output=(w/'receipts'/same[0]['run']/'output').read_text(errors='replace').lower()
  assert any(x in output for x in ['memory','killed','oom']),output[-1000:]
 else:raise AssertionError(('unchanged failed source',m))
