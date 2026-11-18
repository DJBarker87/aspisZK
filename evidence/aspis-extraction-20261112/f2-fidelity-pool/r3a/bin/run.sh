#!/bin/bash
# Status: target not yet established. New emission/ELF bytes; old fixtures by reference.
set -eu
W=$HOME/project-offloads/future-version-20261111
D=$W/f2-r3a
export FV_CAP_G=2
bash "$W/fv_slot.sh" F2R3A-plants-1 600 python3 -I "$D/bin/plants.py"
bash "$W/fv_slot.sh" F2R3A-units-1 600 bash "$W/f2/bin/f2_unit_run.sh" "$D/build/f2run" "$D/full/unit" "$D/full/run-unit"
bash "$W/fv_slot.sh" F2R3A-full-1 1200 bash "$W/f2/bin/f2_run.sh" "$D/build/f2run" "$D/full/fx" "$D/full/run" "$(find "$D/full/fx" -name '*.fixture' -printf '%f\n' | sort | sed 's/\.fixture$//' | paste -sd,)"
bash "$W/fv_slot.sh" F2R3A-extension-1 600 bash "$W/f2/bin/f2_run.sh" "$D/build/f2run" "$D/extension/fx" "$D/extension/run" "$(find "$D/extension/fx" -name '*.fixture' -printf '%f\n' | sort | sed 's/\.fixture$//' | paste -sd,)"
echo completed > "$D/run.done"
