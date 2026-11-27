#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../../.."
python3 fixes/walk2/tree/evidence/p4carry-20261126/tools/walk2.py "$revision" > fixes/walk2/walk.log 2>&1
status=$?
printf '%s\n' "$status" > fixes/walk2/WALK-EXIT
: > fixes/walk2/WALK-DONE
