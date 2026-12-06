#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../.."
while [ ! -f walk/WALK-DONE ]; do sleep 60; done
if [ "$(cat walk/WALK-EXIT)" != 0 ] || [ ! -f walk/STATUS.tsv ] || awk -F '\t' 'NR > 1 && $2 != "compiled" {bad=1} END {exit !bad}' walk/STATUS.tsv; then
  printf '%s\n' 'walk incomplete or has failures; audit deferred' > audit/AUDIT-SKIPPED
  exit 0
fi
bash audit/tree/evidence/guardcarry-20261126/tools/audit_launch.sh "$revision"
