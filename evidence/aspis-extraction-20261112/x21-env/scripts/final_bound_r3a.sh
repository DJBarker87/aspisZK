#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -euo pipefail
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/x21env
L=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
# The prior compiles use unbound's package list, which has one extra Cli root.
# Check the published bound path (Cli absent), a changed environment input.
lp=$(cat "$D/env/lean_path_joint.txt")
bash "$W/fv_slot.sh" X21ENV-r3a-bound-smoke 120 env PATH=/usr/bin:/bin LEAN_PATH="$lp" "$L" -j1 -M7000 -DElab.async=false -R "$D/joint/src" "$D/joint/src/JointSmoke.lean"
set +e
bash "$W/fv_slot.sh" X21ENV-r3a-bound-guard 120 env PATH=/usr/bin:/bin LEAN_PATH="$lp" "$L" -j1 -M7000 -DElab.async=false -R "$D/guard" "$D/guard/Guard.lean"
rc=$?
set -e
test "$rc" = 1
grep -q "unknown module prefix 'AspisPoolHandlerStep'" "$W/receipts/X21ENV-r3a-bound-guard/stdout.log"
printf 'Status: target not yet established\nbound smoke=0; bound stale guard=1; expected module resolution failure\n' > "$D/record/final-bound-results.txt"
