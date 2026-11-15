#!/bin/bash
# Status: target not yet established. Compile the deliberately stale realisation.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f2/r2i
cp -a "$D/pkg" "$D/pkg-stale"
python3 - "$D/pkg-stale/AspisX2/FunsExternal.lean" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text();a=s.index('unsafe def invokeReturnImpl');b=s.index('@[noinline] unsafe def invokeImpl',a); x=s[a:b]; assert x.count('let (p, d) := st.returnData')==1
x=x.replace('let st ← F2.stateRef.get\n    F2.stateRef.set','let st ← F2.stateRef.get\n    let stale := st.returnData\n    F2.stateRef.set',1).replace('let (p, d) := st.returnData','let (p, d) := stale');p.with_suffix('.new').write_text(s[:a]+x+s[b:]);p.with_suffix('.new').rename(p)
PY
cp -a "$D/build" "$D/build-stale"
bash "$D/bin/f2_compile.sh" "$D/pkg-stale" "$W/r2i/x7/runs/f75314f3394/pool/aeneas/raw/AspisX2" "$D/build-stale" AspisX2/FunsExternal
