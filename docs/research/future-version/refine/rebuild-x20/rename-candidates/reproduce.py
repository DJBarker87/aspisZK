#!/usr/bin/env python3
"""Reproduce the review-only text from the frozen Git blob; never install it."""
from pathlib import Path
import hashlib, json, subprocess
D=Path(__file__).resolve().parent
r=json.loads((D/'sliceArrayEq.json').read_text())
original=subprocess.check_output(['git','show',r['source_revision']+':'+r['original_path']])
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(original)==r['original_sha256']
old=r['old_reference'].encode();new=r['new_reference'].encode()
assert original.count(old)==1
candidate=original.replace(old,new)
assert sha(candidate)==r['candidate_sha256']
assert candidate.replace(new,old)==original
assert candidate==(D/'CoreArraySliceOps_sliceArrayEq_x20.lean.txt').read_bytes()
print(json.dumps({'source_sha256':sha(original),'candidate_sha256':sha(candidate),'inverse_map_bytes_equal':True,'output':'existing review text verified; no formal file written'},indent=2))
