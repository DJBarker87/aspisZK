#!/usr/bin/env python3
"""Status: target not yet established. Run on host; reuse only, never compile."""
from pathlib import Path
import hashlib,json,shutil
W=Path('/home/dombarker/project-offloads/future-version-20261111')
src=W/'p0/acc/src-r36/EntryOwnerX21.lean'
obj=W/'p0/acc/objs-x21/EntryOwnerX21.olean'
dest=W/'state-rekey/objs-x21/EntryOwnerX21.olean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src)=='db6ac0316cf5030751c497166643102bc8d31ba7e7da98283132b0f276b97758'
assert sha(obj)=='fff49f56bfd6d5f16f788754249bfce7c0571cd0d27224fbcdfb2f1166b40070'
if dest.exists():assert sha(dest)==sha(obj)
else:shutil.copyfile(obj,dest)
assert sha(dest)==sha(obj)
print(json.dumps(dict(source=str(src),source_sha256=sha(src),origin_object=str(obj),copied_object=str(dest),object_sha256=sha(obj),recompiled=False)))
