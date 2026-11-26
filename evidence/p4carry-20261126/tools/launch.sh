#!/bin/bash
set -u
revision=${1:?revision}
cd "$(dirname "$0")/../../../.."
python3 tree/evidence/p4carry-20261126/tools/walk.py "$revision" > walk.log 2>&1
status=$?
printf '%s\n' "$status" > WALK-EXIT
: > WALK-DONE
