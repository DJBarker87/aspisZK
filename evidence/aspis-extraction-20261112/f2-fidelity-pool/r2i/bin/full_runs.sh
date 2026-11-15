#!/bin/bash
# Status: target not yet established. Plants precede the positive comparisons.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f2/r2i
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-plants-full-1 1800 python3 -I "$D/bin/controls.py" plants full
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-units-1 1800 bash "$W/f2/bin/f2_unit_run.sh" "$D/build/f2run" "$D/full/unit" "$D/full/run-unit"
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-s1-1 1800 bash "$W/f2/bin/f2_run.sh" "$D/build/f2run" "$D/full/fx" "$D/full/run-s1" pool-initialize
ALL=$( (ls "$D/full/specs/gen"; ls "$D/full/specs/fix"; ls "$D/full/specs/extra"; ls "$D/full/specs/worst"; ls "$D/full/specs/seq") | sed 's/\.spec\.json$//' | grep -vx pool-initialize | paste -sd,)
F2_STOP=1 FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-s2-1 7200 bash "$W/f2/bin/f2_run.sh" "$D/build/f2run" "$D/full/fx" "$D/full/run-s2" "$ALL"
echo completed > "$D/full-runs.done"
