#!/bin/bash
# Run once per changed object snapshot. Raw output stays on the build host.
set -eu
: "${W:?}" "${LIB_ROOT:?}" "${AUDIT_REVISION:?}" "${AUDIT_RUN:?}"
[[ "$AUDIT_RUN" =~ ^[A-Za-z0-9_-]+$ ]] || exit 96
receipt="$W/receipts/$AUDIT_RUN"
[ ! -e "$receipt/result.json" ] || exit 97
mkdir -p "$receipt"
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 39845888 ] || exit 94
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2
export STREAMB_CAP_G=6
"$HOME/streamb-slots/turn.sh" > "$receipt/admission" 2>&1
cd "$LIB_ROOT"
set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 \
 /usr/bin/time -f '%e\t%M\t%W' -o "$receipt/time" timeout -k 5s 600s \
 lake env lean -j1 -M5000 -DElab.async=false --run "$W/src/UnifyObjectImports.lean" "$W/objects" "${OBJECT_ORDER:-$W/ORDER.tsv}" > "$receipt/output" 2>&1
rc=$?
set -e
export AUDIT_EXIT="$rc"
python3 "$W/tools/object_imports.py" receipt
[ "$rc" -eq 0 ] && touch "$receipt/DONE"
exit "$rc"
