#!/bin/bash
# Status: target not yet established. Existing stack comparison, explicit final builds.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
O=$W/r2i/results/stack-final
mkdir -p "$O/candidate/verifier" "$O/candidate/pool"
python3 - "$W/r2i/results/real-builds-1" "$O/candidate" <<'PYCODE'
import sys
from pathlib import Path
src,out=map(Path,sys.argv[1:])
for p,n in [('verifier','measurement'),('pool','pool')]:
 text='\n'.join(x for x in (src/(n+'.log')).read_text().splitlines() if 'Stack offset' in x)+'\n'
 new=out/p/'stack.new';new.write_text(text);new.rename(out/p/'stack.txt')
PYCODE
python3 -I "$W/r2i/x7/bin/fv_emit_stack.py" "$W/y1/final/runs/pin-677d4b17d78/sbf" "$O/candidate" "$W/r2i/x7/runs/f75314f3394" > "$O/stack-compare.tsv.new"
mv "$O/stack-compare.tsv.new" "$O/stack-compare.tsv"
tail -2 "$O/stack-compare.tsv"
