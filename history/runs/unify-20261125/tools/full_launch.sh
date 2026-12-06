#!/bin/bash
# Fresh reconstruction only. W is a new source-only lane, never the retained lane.
set -eu
: "${W:?}" "${LIB_ROOT:?}" "${AENEAS_OBJECTS:?}"
export W LIB_ROOT AENEAS_OBJECTS STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh" > "$W/full-admission" 2>&1
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 \
 /usr/bin/time -v -o "$W/full-time" python3 "$W/tools/full_controller.py"
