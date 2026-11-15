#!/bin/bash
# Status: target not yet established. Dependencies, plants, then actual comparisons.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f2/r2i
for a in F2R-standin-3 F2R-decode-build-1; do
  while [ ! -f "$W/receipts/$a/exit" ]; do sleep 60; done
  test "$(cat "$W/receipts/$a/exit")" = 0
done
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-decode-run-1 1800 "$D/bin-tools/f2_decode_result" "$D/standin/src/return.bin"
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-adversarial-generate-2 1800 python3 -I "$D/bin/adversarial.py"
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-plants-adversarial-1 1800 python3 -I "$D/bin/controls.py" plants adversarial
NAMES=$(ls "$D/adversarial-v2/fx/"*.fixture | xargs -n1 basename | sed 's/\.fixture$//' | paste -sd,)
F2_STOP=1 FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-adversarial-run-1 1800 bash "$W/f2/bin/f2_run.sh" "$D/build/f2run" "$D/adversarial-v2/fx" "$D/adversarial-v2/run" "$NAMES"
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-origin-synthetic-1 1800 python3 -I "$D/bin/origin_synthetic.py"
echo completed > "$D/adversarial-runs.done"
