#!/bin/bash
set -u
revision=${1:?}
label=${2:?}
module=${3:?}
W="$HOME/project-offloads/qpcorollary-20261127"
python3 "$W/$revision/tree/evidence/qpcorollary-20261127/tools/host_target.py" "$revision" "$label" "$module" > "$W/$revision/$label.launcher" 2>&1
