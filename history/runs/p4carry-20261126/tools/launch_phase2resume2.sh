#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../.."
python3 phase2resume2/tree/evidence/p4carry-20261126/tools/walk_phase2resume2.py "$revision" > phase2resume2/walk.log 2>&1
rc=$?
printf '%s\n' "$rc" > phase2resume2/WALK-EXIT
: > phase2resume2/WALK-DONE
if [ "$rc" = 0 ] && [ -f phase2resume2/STATUS.tsv ] && ! awk -F '\t' 'NR > 1 && $2 != "compiled" {bad=1} END {exit !bad}' phase2resume2/STATUS.tsv; then
  python3 phase2audit/tree/evidence/p4carry-20261126/tools/audits_phase2.py "$revision" phase2resume2/STATUS.tsv > phase2audit/audit.log 2>&1
  rc=$?
  printf '%s\n' "$rc" > phase2audit/AUDIT-EXIT
  : > phase2audit/AUDIT-DONE
else
  printf '%s\n' 'resumed walk incomplete or has failures; audit deferred' > phase2resume2/AUDIT-SKIPPED
fi
