#!/bin/bash
# Status: target not yet established. Post-only retry with a fresh gate-output directory.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
R=$B/x7/runs/d634ff96a62
mkdir "$B/results/emission-post-2"
for f in steps steps.tsv gates.txt notes.txt; do
 test ! -e "$R/$f" || cp -a "$R/$f" "$B/results/emission-post-2/"
done
mv "$R/gates" "$B/results/emission-post-2/gates"
mkdir "$R/gates"
KEEP_TARGET=1 FV_ATTEMPT_PREFIX=R2IB FV_X7_ROOT="$B/x7" bash "$B/x7/bin/fv_emit_candidate.sh" r2ib/src-d634ff96a62 d634ff96a62 --post 3 > "$B/emission-post3-driver.log" 2>&1
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-emission-metadata-1 120 bash "$B/bin/emission_metadata.sh" > "$B/results/emission-metadata.log" 2>&1
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-duplicate-1 120 python3 -I "$B/bin/r2i_duplicate_scan.py" "$B/x7/runs/d634ff96a62" "$B/results/duplicate" > "$B/results/duplicate.log" 2>&1
printf '0\n' > "$B/emission-followup.done.new"
mv "$B/emission-followup.done.new" "$B/emission-followup.done"
