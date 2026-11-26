#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../../.."
python3 fixes/walk6/tree/evidence/p4carry-20261126/tools/walk6.py "$revision" > fixes/walk6/walk.log 2>&1
status=$?
printf '%s\n' "$status" > fixes/walk6/WALK-EXIT
: > fixes/walk6/WALK-DONE
