#!/bin/bash
# One module per admitted scope, adapted from the unified walk's target.sh.
set -eu
: "${W:?}" "${LIB_ROOT:?}" "${AENEAS_OBJECTS:?}" "${BASE_OBJECTS:?}" "${CERT_OBJECTS:?}"
module=$1; attempt=$2
[[ "$module" =~ ^[A-Za-z_][A-Za-z0-9_.]*$ && "$attempt" =~ ^[A-Za-z0-9_-]+$ ]] || exit 96
rel=${module//.//}; receipt="$W/receipts/$attempt"
[ ! -e "$receipt/result.json" ] || exit 97
mkdir -p "$receipt" "$(dirname "$W/objects/$rel.olean")"
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 67108864 ] || exit 94
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2
LEAN_PATH="$W/objects:$BASE_OBJECTS:$CERT_OBJECTS"
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
 LEAN_PATH="$LEAN_PATH:$LIB_ROOT/.lake/packages/$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$LEAN_PATH:$AENEAS_OBJECTS"
mem=$(python3 -c 'import csv,sys; rows={r["module"]:r for r in csv.DictReader(open(sys.argv[1]),delimiter="\t")}; print(5000 if rows.get(sys.argv[2],{}).get("layer")=="2" or sys.argv[2].startswith("RootsAudit_AspisPrivacyCertificate") else 5500)' "$W/MANIFEST.tsv" "$module")
cap=6; high=5
if [ "${ROOTSWITCH_BIN_ONEOFF:-}" = approved ]; then
 [ "$module" = BinHonestStartFrames ] || exit 95
 cap=8; high=7; mem=7000
fi
python3 "$W/tools/guard.py" "$module"
export STREAMB_CAP_G="$cap"
"$HOME/streamb-slots/turn.sh" > "$receipt/admission" 2>&1
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 67108864 ] || exit 94
extra=()
case "$module" in
 AspisFormal.CircleFibreRoots) extra=(-DmaxRecDepth=20000);;
 R0P.CircleSampler) extra=(-DmaxHeartbeats=1000000);;
esac
cd "$LIB_ROOT"
set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh="${high}G" -p MemoryMax="${cap}G" -p MemorySwapMax=0 \
 /usr/bin/time -f '%e\t%M\t%W' -o "$receipt/time" timeout -k 5s 600s lake env env LEAN_PATH="$LEAN_PATH" lean \
 --root="$W/src" -j1 -M"$mem" -DElab.async=false "${extra[@]}" -o "$W/objects/$rel.olean" "$W/src/$rel.lean" > "$receipt/output" 2>&1
rc=$?
set -e
python3 "$W/tools/receipt.py" "$module" "$attempt" "$rc" "$cap" "$mem"
exit "$rc"
