#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../../.."
python3 fixes/walk3/tree/evidence/p4carry-20261126/tools/walk3.py "$revision" > fixes/walk3/walk.log 2>&1
status=$?
printf '%s\n' "$status" > fixes/walk3/WALK-EXIT
: > fixes/walk3/WALK-DONE
