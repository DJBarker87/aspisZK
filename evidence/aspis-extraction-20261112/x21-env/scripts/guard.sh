#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
# Candidate-path diagnostic only; packaging is still blocked.
set -euo pipefail
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/x21env
L=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
mkdir -p "$D/guard"
printf 'import AspisPoolHandlerStep\n' > "$D/guard/Guard.lean"
base="$W/x20/aeneas-objs:$(cat "$W/x20/packages-path.txt")"
candidate="$D/joint/out:$base"
printf '%s\n' "$candidate" > "$D/record/candidate-lean-path.txt"
# Contaminated control imports an actual landed pre-R3A object.
plant="$W/p0/rebuild-x20/round8/out:$W/p0/rebuild-x20/round7/bound/out:$W/p0/rebuild-x20/round6/bound/out:$W/x20/joint/out:$base"
set +e
bash "$W/fv_slot.sh" X21ENV-stale-control 120 env PATH=/usr/bin:/bin LEAN_PATH="$plant" "$L" -j1 -M7000 -DElab.async=false -R "$D/guard" "$D/guard/Guard.lean" > "$D/record/stale-control.log" 2>&1
control=$?
bash "$W/fv_slot.sh" X21ENV-stale-excluded 120 env PATH=/usr/bin:/bin LEAN_PATH="$candidate" "$L" -j1 -M7000 -DElab.async=false -R "$D/guard" "$D/guard/Guard.lean" > "$D/record/stale-excluded.log" 2>&1
excluded=$?
set -e
printf 'contaminated_control_exit=%s\ncandidate_excluded_exit=%s\n' "$control" "$excluded" > "$D/record/guard-results.txt"
test "$control" = 0
test "$excluded" = 1
# Verify this is the expected resolution failure, not a theorem/elaboration error.
grep -q "AspisPoolHandlerStep" "$W/receipts/X21ENV-stale-excluded/stdout.log"
grep -Eq 'unknown module prefix|does not exist|object file' "$W/receipts/X21ENV-stale-excluded/stdout.log"
printf 'Candidate exclusion diagnostic PASS; contaminated control was importable.\n' >> "$D/record/guard-results.txt"
