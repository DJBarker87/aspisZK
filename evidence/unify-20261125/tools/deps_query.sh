#!/bin/bash
# Header queries only: no elaboration, object creation, or failed-source retry.
set -eu
: "${W:?}" "${LIB_ROOT:?}" "${QUERY_RUN:?}"
mode=$1
[[ "$QUERY_RUN" =~ ^[A-Za-z0-9_-]+$ && "$mode" =~ ^(before|selected)$ ]] || exit 96
receipt="$W/receipts/$QUERY_RUN"
[ ! -e "$receipt/result.json" ] || exit 97
mkdir -p "$receipt"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2
LEAN_PATH="$W/objects"
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
 LEAN_PATH="$LEAN_PATH:$LIB_ROOT/.lake/packages/$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$LEAN_PATH:$HOME/project-offloads/future-version-20261111/x20/aeneas-objs"
export STREAMB_CAP_G=6
"$HOME/streamb-slots/turn.sh" > "$receipt/admission" 2>&1
cd "$LIB_ROOT"
set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 \
 /usr/bin/time -f '%e\t%M\t%W' -o "$receipt/time" timeout -k 5s 600s python3 "$W/tools/deps_query.py" run "$mode" > "$receipt/output" 2>&1
rc=$?
set -e
export QUERY_EXIT="$rc"
python3 "$W/tools/deps_query.py" receipt "$mode"
touch "$receipt/DONE"
exit "$rc"
