#!/bin/bash
# Status: target not yet established. RuntimeAtomic6: UNADOPTED, unused.
# Only the new gap/violator module; reuse unchanged X20 objects.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
module=AspisStateSystemFundingGap10
attempt=$1
test ! -e "$W/HOLD"
export FV_CAP_G=8
export LEAN_PATH="$W/state-1/out:$W/p0/vault/objs-x20:$W/p0/acc/objs-x20:$(cat "$W/p0/rebuild-x20/final/lean_path_pool_bind.txt")"
cd "$W/state-1/src"
sha256sum "$module.lean" > "$W/state-1/$attempt-input.sha256"
printf '%s\n' "$LEAN_PATH" > "$W/state-1/$attempt-lean-path.txt"
bash "$W/fv_slot.sh" "$attempt" 60 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o "$W/state-1/out/$module.olean" "$module.lean"
