#!/bin/bash
# Status: target not yet established. RuntimeAtomic6: named UNADOPTED hypothesis.
# Changed files only; X20, default 8 GiB.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
module=$1
attempt=$2
test ! -e "$W/HOLD"
export FV_CAP_G=8
export LEAN_PATH="$W/state-1/out:$W/p0/acc/objs-x20:$(cat "$W/p0/rebuild-x20/final/lean_path_pool_bind.txt")"
cd "$W/state-1/src"
sha256sum "$module.lean" > "$W/state-1/$attempt-input.sha256"
printf '%s\n' "$LEAN_PATH" > "$W/state-1/$attempt-lean-path.txt"
bash "$W/fv_slot.sh" "$attempt" 60 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o "$W/state-1/out/$module.olean" "$module.lean"
