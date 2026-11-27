#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../.."
python3 phase2/tree/evidence/p4carry-20261126/tools/walk_phase2.py "$revision" > phase2/walk.log 2>&1
status=$?
printf '%s\n' "$status" > phase2/WALK-EXIT
: > phase2/WALK-DONE
