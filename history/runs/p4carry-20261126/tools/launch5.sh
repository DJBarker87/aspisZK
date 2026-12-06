#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../../.."
python3 fixes/walk5/tree/evidence/p4carry-20261126/tools/walk5.py "$revision" > fixes/walk5/walk.log 2>&1
status=$?
printf '%s\n' "$status" > fixes/walk5/WALK-EXIT
: > fixes/walk5/WALK-DONE
