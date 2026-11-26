#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../.."
while [ ! -f phase2/WALK-DONE ]; do sleep 60; done
if [ "$(cat phase2/WALK-EXIT)" != 0 ] || [ ! -f phase2/STATUS.tsv ] || awk -F '\t' 'NR > 1 && $2 != "compiled" {bad=1} END {exit !bad}' phase2/STATUS.tsv; then
  printf '%s\n' 'walk incomplete or has failures; audit deferred' > phase2audit/AUDIT-SKIPPED
  exit 0
fi
bash phase2audit/tree/evidence/p4carry-20261126/tools/audit_launch_phase2.sh "$revision"
