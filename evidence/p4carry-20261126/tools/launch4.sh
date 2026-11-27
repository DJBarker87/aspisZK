#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../../.."
python3 fixes/walk4/tree/evidence/p4carry-20261126/tools/walk4.py "$revision" > fixes/walk4/walk.log 2>&1
status=$?
printf '%s\n' "$status" > fixes/walk4/WALK-EXIT
: > fixes/walk4/WALK-DONE
