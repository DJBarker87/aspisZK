#!/bin/bash
# Status: target not yet established. Every heavy phase runs through the capped driver.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-runtime-heap-coverage-1 120 python3 -I "$B/bin/runtime_heap_coverage.py" "$B" > "$B/results/runtime-heap-coverage.log" 2>&1
df -h "$W" > "$B/results/emission-disk-before.txt"
FV_ATTEMPT_PREFIX=R2IB FV_X7_ROOT="$B/x7" bash "$B/x7/bin/fv_emit_candidate.sh" r2ib/src-d634ff96a62 d634ff96a62 --no-sbf > "$B/emission-driver.log" 2>&1
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-emission-metadata-1 120 bash "$B/bin/emission_metadata.sh" > "$B/results/emission-metadata.log" 2>&1
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-duplicate-1 120 python3 -I "$B/bin/r2i_duplicate_scan.py" "$B/x7/runs/d634ff96a62" "$B/results/duplicate" > "$B/results/duplicate.log" 2>&1
printf '0\n' > "$B/emission-followup.done.new"
mv "$B/emission-followup.done.new" "$B/emission-followup.done"
