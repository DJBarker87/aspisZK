#!/bin/bash
set -eu
label=${1:?}; module=${2:?}; revision=${3:?}; source=${4:?}; expected=${5:?}
[[ "$label" =~ ^[a-zA-Z0-9_-]+$ && "$module" =~ ^[a-zA-Z0-9_]+$ && "$revision" =~ ^[0-9a-f]+$ && "$source" =~ ^[a-zA-Z0-9_./-]+$ ]] || exit 96
[[ "$expected" =~ ^[0-9a-f]{64}$ ]] || exit 96
W=$(pwd); job="$W/fixes/$label"; file="$job/tree/$source"; receipt="$job/receipt"; mkdir "$receipt"
actual=$(sha256sum "$file" | cut -d' ' -f1); [ "$actual" = "$expected" ] || { printf '95\n' > "$receipt/exit"; exit 0; }
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 65011712 ] || { printf '94\n' > "$receipt/exit"; exit 0; }
LIB="$HOME/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean"; R="$HOME/project-offloads/rootswitch"
LEAN_PATH="$W/objects:$R/objects-emission:$R/objects:$HOME/project-offloads/codex-pv-unify-20261125/objects:$HOME/project-offloads/codex-pv-unify-cert-20261125/objects"
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do p="$LIB/.lake/packages/$pkg/.lake/build/lib/lean"; [ ! -d "$p" ] || LEAN_PATH="$LEAN_PATH:$p"; done
LEAN_PATH="$LEAN_PATH:$HOME/project-offloads/future-version-20261111/x20/aeneas-objs"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2 STREAMB_CAP_G=6
"$HOME/streamb-slots/turn.sh" > "$receipt/admission" 2>&1
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 65011712 ] || { printf '94\n' > "$receipt/exit"; exit 0; }
printf '%s\n' "$revision" > "$receipt/revision"; sha256sum "$file" | cut -d' ' -f1 > "$receipt/hash"
cd "$LIB"; set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 /usr/bin/time -f '%e\t%M\t%W' -o "$receipt/time" timeout -k 5s 600s lake env env LEAN_PATH="$LEAN_PATH" lean --root="$(dirname "$file")" -j1 -M5000 -DElab.async=false -o "$W/objects/$module.olean" "$file" > "$receipt/output" 2>&1
rc=$?; printf '%s\n' "$rc" > "$receipt/exit"; touch "$receipt/DONE"
