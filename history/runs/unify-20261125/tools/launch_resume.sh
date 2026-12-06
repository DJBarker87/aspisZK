#!/bin/bash
# Detached continuation after the original source walk; never a second controller.
set -eu
: "${RESUME_LABEL:?}"
export W="$HOME/project-offloads/codex-pv-unify-20261125"
export LIB_ROOT="$HOME/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean"
export AENEAS_OBJECTS="$HOME/project-offloads/future-version-20261111/x20/aeneas-objs"
[ -e "$W/DONE" ] && [ ! -e "$W/DONE-$RESUME_LABEL" ]
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh" > "$W/$RESUME_LABEL-admission" 2>&1
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 \
 /usr/bin/time -v -o "$W/$RESUME_LABEL-time" python3 "$W/tools/resume.py"
