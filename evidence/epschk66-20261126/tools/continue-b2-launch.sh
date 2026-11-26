#!/bin/bash
set -eu
W="$HOME/project-offloads/epschk66-20261126"
R="$W/controller-b2-after60"
mkdir "$R"
exec >"$R/launcher" 2>&1
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh" >"$R/admission" 2>&1
set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 "$W/evidence/epschk66-20261126/tools/continue-b2.py"
rc=$?
printf '%s\n' "$rc" >"$R/exit"
touch "$R/DONE"
