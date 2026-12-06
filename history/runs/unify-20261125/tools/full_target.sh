#!/bin/bash
# Adapted from compose/repair_target.sh at 47a33a7680e and code build runner at 84d7fb237ab.
set -eu
: "${W:?}" "${LIB_ROOT:?}" "${AENEAS_OBJECTS:?}"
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
cap=6; high=5; mem=5500
if awk -F '\t' -v target="$module" 'NR>1 && $1==target {found=1} END {exit !found}' "$W/MANIFEST-cert.tsv"; then mem=5000; fi
case "$module" in UnifyCertificateAudit|UnifyCertAudit_*) mem=5000;; esac
if [ "$module" = UnifyProbe ]; then mem=5000; fi
# This label is reserved for a lead-authorized correction to the old code runner.
# It is NEVER scheduled by either source-walk controller.
if [ "$attempt" = geometry-runner-match-1 ]; then
 [ "$module" = R1Line18Geometry ] && [ "${LEAN_MATCH_CODE_RUNNER:-}" = approved ] || exit 95
 [ "$(sha256sum "$W/src/$rel.lean" | cut -d ' ' -f1)" = aea9a5746cc57820484e64b515704e18c0f882cf1e37cc8fb2201c5ac45c5bbd ] || exit 95
fi
if [ "$attempt" = emission-runner-match-1 ]; then
 [ "$module" = ProverAspis.Funs ] && [ "${LEAN_MATCH_CODE_RUNNER:-}" = approved ] || exit 95
 [ "$(sha256sum "$W/src/$rel.lean" | cut -d ' ' -f1)" = 8787368c7877d03142d600f16c17811a06a3c399948a3da0b3396c41e23e03ad ] || exit 95
 mem=5500
fi
# U1: selected x6 bytes first use 5G/6G -M5500; only a recorded memory failure
# authorizes the named one-off 7G/8G attempt, never a third attempt.
if [ "$attempt" = bin-start-frames-oneoff-1 ]; then
 [ "$module" = BinHonestStartFrames ] && [ "${BIN_START_ONEOFF:-}" = approved ] || exit 95
 cap=8; high=7; mem=7000
fi
# Forbid repeating any accepted source or any unapproved identical failure.
python3 "$W/tools/target_guard.py" "$module" "$attempt"

# Do not let a future controller accidentally retry either unchanged failure.
case "$module" in
 ProverAspis.Funs) [ ! -e "$W/receipts/closure-00175/result.json" ] || [ "$attempt" = emission-runner-match-1 ] || exit 95;;
 R1Line18Geometry) [ ! -e "$W/receipts/closure-00402/result.json" ] || [ "$attempt" = geometry-runner-match-1 ] || exit 95;;
esac
export STREAMB_CAP_G="$cap"
"$HOME/streamb-slots/turn.sh" > "$receipt/admission" 2>&1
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
