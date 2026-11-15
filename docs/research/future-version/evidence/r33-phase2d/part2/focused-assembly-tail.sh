#!/bin/bash
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
while read -r attempt target; do
  bash "$W/fv_slot.sh" "$attempt" 300 bash "$W/r33/compile.sh" "$target"
done <<'TARGETS'
R33-2d-joined-1 AspisR33FailureBoundJoined
R33-2d-numeric-1 AspisR33NumericBound
R33-2d-model-1 AspisR33FailureBoundModel
TARGETS
