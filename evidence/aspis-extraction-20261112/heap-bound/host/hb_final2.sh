#!/bin/bash
# Status: target not yet established. Time expected in final trace/bound/provenance scans, no build.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
python3 "$D/bin/hb_trace_report.py" > "$D/layouts-final.txt"
python3 "$D/bin/hb_bounds.py" "$D" > "$D/bounds-check-final.txt"
python3 "$D/bin/hb_finish.py" > "$D/final-check.txt"
