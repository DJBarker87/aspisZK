#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -euo pipefail
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/x21env
R=$D/runs/4d5140e0925
S=$W/pool-r3a/x7/runs/4d5140e0925
mkdir -p "$D/record" "$R"
for pair in verifier:AspisX1 pool:AspisX2; do
  p=${pair%:*}; ns=${pair#*:}
  mkdir -p "$R/$p/aeneas/raw/$ns"
  for m in Types Funs TypesExternal_Template FunsExternal_Template; do
    test ! -e "$R/$p/aeneas/raw/$ns/$m.lean"
    cp "$S/$p/aeneas/raw/$ns/$m.lean" "$R/$p/aeneas/raw/$ns/$m.lean"
  done
  cp "$S/$p/externals.tsv" "$R/$p/externals.tsv"
done
find "$R" -type f -print0 | sort -z | xargs -0 sha256sum > "$D/record/raw-copy.sha256"
sha256sum "$W/x7/bin/"fv_package_joint* > "$D/record/installed-driver.sha256"
cp "$W/x7/bin/fv_package_joint_inputs.json" "$D/record/installed-inputs.json"
set +e
bash "$W/x7/bin/fv_package_joint.sh" "$R" --attempt-prefix X21ENV-preflight > "$D/record/entrypoint.log" 2>&1
rc=$?
set -e
printf '%s\n' "$rc" > "$D/record/entrypoint.exit"
test "$rc" = 1
# Diagnostic of the second, independent blocker. This invokes the installed
# worker with its unchanged sealed-input predicate, not an accepting replacement.
set +e
PYTHONDONTWRITEBYTECODE=1 bash "$W/fv_slot.sh" X21ENV-audited-input-preflight 120 python3 "$W/x7/bin/fv_package_joint.py" _package "$R" > "$D/record/audited-input.log" 2>&1
rc=$?
set -e
printf '%s\n' "$rc" > "$D/record/audited-input.exit"
test "$rc" = 1
test ! -e "$R/joint"
