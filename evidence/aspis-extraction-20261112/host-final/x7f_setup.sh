#!/bin/bash
# Status: target not yet established
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
X=$W/x7f
mkdir "$X/bin.new"
tar xf "$X/bin.tar" -C "$X/bin.new"
cp -a "$W/x7/bin/trust" "$X/bin.new/trust"
mv "$X/bin.new" "$X/bin"
cp -a "$W/r2i/x7/bin/trust" "$X/trust-rehearsal"
# Same archive/support-tree recipe as fv_frz_tree.sh, with temporary files inside this lane.
cp -a "$W/src-cand1" "$X/src-f75314f3394"
S=$X/src-f75314f3394
rm -rf "$S/crates" "$S/programs" "$S/tools" "$S/Cargo.toml" "$S/Cargo.lock"
tar xf "$X/source.tar" -C "$S"
printf '%s\n' f75314f33946a170d44430cc4575102a6a034b53 > "$S/FROZEN_COMMIT"
sha256sum "$X/source.tar" | cut -d' ' -f1 > "$S/FROZEN_ARCHIVE_SHA256"
(cd "$S" && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1) > "$S/FROZEN_TREE_SHA256"
diff -qr "$W/x7/bin/trust" "$X/bin/trust"
# New list plants: each omitted boundary must make gate (i) fail before the real checks.
mkdir "$X/list-plants"
for P in verifier pool; do
 python3 - "$X/bin/fv_emit_cfg_$P.json" "$X/list-plants/$P.json" <<'PY'
import json,sys
c=json.load(open(sys.argv[1]));c['return_data_boundaries']=[]
with open(sys.argv[2]+'.new','w') as f:json.dump(c,f)
import os;os.replace(sys.argv[2]+'.new',sys.argv[2])
PY
 NS=$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["ns"])' "$X/bin/fv_emit_cfg_$P.json")
 set +e
 python3 -I "$X/bin/fv_emit_bodiless.py" "$W/r2i/x7/runs/f75314f3394/$P/aeneas/raw/$NS" "$X/list-plants/$P.json" > "$X/list-plants/$P.txt"
 RC=$?
 set -e
 test "$RC" = 1
 grep 'gate (i).*FAIL unexpected:.*return_data_v1' "$X/list-plants/$P.txt"
 python3 -I "$X/bin/fv_emit_bodiless.py" "$W/r2i/x7/runs/f75314f3394/$P/aeneas/raw/$NS" "$X/bin/fv_emit_cfg_$P.json" > "$X/list-plants/$P-real.txt"
done
