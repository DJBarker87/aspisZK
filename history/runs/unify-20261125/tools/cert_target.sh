#!/bin/bash
# Adapted from compose/repair_target.sh at 47a33a7680e and code build runner at 84d7fb237ab.
set -eu
: "${W:?}" "${LIB_ROOT:?}" "${AENEAS_OBJECTS:?}" "${BASE_OBJECTS:?}"
module=$1; attempt=$2
[[ "$module" =~ ^[A-Za-z_][A-Za-z0-9_.]*$ && "$attempt" =~ ^[A-Za-z0-9_-]+$ ]] || exit 96
rel=${module//.//}; receipt="$W/receipts/$attempt"
[ ! -e "$receipt/result.json" ] || exit 97
mkdir -p "$receipt" "$(dirname "$W/objects/$rel.olean")"
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 65011712 ] || exit 94
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2
LEAN_PATH="$W/objects"
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
 LEAN_PATH="$LEAN_PATH:$LIB_ROOT/.lake/packages/$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$LEAN_PATH:$AENEAS_OBJECTS"
cap=6; high=5; mem=5000
case "$module" in AspisRR*|AspisGeneric*) mem=5500;; esac
# Certificate recipe of record: instance BUILD.md at 931f76314fe, -M5000.
# Retained first-walk objects are referenced, never copied or recompiled.
LEAN_PATH="$W/objects:$BASE_OBJECTS"
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
 LEAN_PATH="$LEAN_PATH:$LIB_ROOT/.lake/packages/$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$LEAN_PATH:$AENEAS_OBJECTS"
python3 "$W/tools/target_guard.py" "$module" "$attempt"
export STREAMB_CAP_G="$cap"
"$HOME/streamb-slots/turn.sh" > "$receipt/admission" 2>&1
cd "$LIB_ROOT"
set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 \
 /usr/bin/time -f '%e\t%M\t%W' -o "$receipt/time" timeout -k 5s 600s lake env env LEAN_PATH="$LEAN_PATH" lean \
 --root="$W/src" -j1 -M"$mem" -DElab.async=false -o "$W/objects/$rel.olean" "$W/src/$rel.lean" > "$receipt/output" 2>&1
rc=$?
set -e
python3 "$W/tools/receipt.py" "$module" "$attempt" "$rc" "$cap" "$mem"
exit "$rc"
