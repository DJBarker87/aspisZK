#!/usr/bin/env bash
# Stages the main source tree, the verifier refinement sources and the COUPLING15 sources.  None needs objects.
source "$(dirname "$0")/common.sh"
[[ ! -e "$MAIN" && ! -e "$VREF" && ! -e "$COUPLING15" && ! -e "$WORK/preflight" && ! -e "$WORK/run" ]]
python3 -B "$V2/replay/stage_pin7.py" "$MAIN" \
  --verifier-raw "$RAW/AspisV2" --prover-raw "$RAW/AspisV2Prover" --pool-raw "$RAW/AspisV2Pool"
python3 -B "$V2/compose/refine9.py" "$V2/refine" "$MAIN/src" "$VREF"
mkdir "$COUPLING15" "$WORK/preflight" "$WORK/run"
(cd "$COUPLING15" && bash "$V2/coupling15/check.sh" --check)
