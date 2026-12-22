#!/usr/bin/env bash
# Run inside a fresh port5b --compiled-only --with-prover5 stage.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
cache=$(realpath "${PROVER_CACHE:?}")
base=$(realpath "${PIN5_BASE:?}")
[[ ! -e lib && ! -L lib && ! -e logs && ! -L logs && ! -e lakefile.toml && -d src && ! -L src ]]
for p in AspisV2 AspisV2Prover; do
  for root in "$cache" "$base"; do
    cmp "src/$p/Funs.lean" "$root/src/$p/Funs.lean"
  done
done
(cd "$cache/src" && awk 'NR>1 {print $6 "  " $1 ".lean"}' "$v2/prover12/runs.tsv" | sha256sum --quiet -c -)
BCHLINK_LIB="$cache/lib:${BCHLINK_LIB:?}" bash "$v2/coupling/check.sh" \
  Driver Seed Parametric Running Stopping Monitor MonitorFor
python3 -B "$v2/coupling2/lift.py" "$cache/src" src
python3 -B "$here/stage.py"
python3 -B "$here/geometry.py"
bash "$here/check.sh" UniversalMask UniversalWord Window UniversalTerminal MaskRoute MaskOrder \
  TraceOrder5 ClientRun Adaptive Domain Distance Setup Derivation CounterBridge TraceDraw \
  Columns Trees Pointwise Attempt Frames Join Logged UniversalCheckpoint UniversalPayment \
  UniversalSeed UniversalState UniversalReplay UniversalBase UniversalSums UniversalProject \
  UniversalHelpers UniversalPrefix UniversalFrames UniversalPieces SettlementLog ColumnValues \
  MaskCursor MaskRead MaskPayment ReachedLaw GeneralGeometry GeneralProjection ReplayGeometry \
  WalletFields WalletTransition UniversalAttempt UniversalStop UniversalJoin Physical CampaignLog RankDecision \
  RankStop Disclose CombinedHistory Pathwise PrivacyBits
python3 -B "$here/audit.py"
