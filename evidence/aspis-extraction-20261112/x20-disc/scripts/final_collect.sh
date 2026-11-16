#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
python3 "$W/x20/scripts/aux_summary.py" > "$W/x20/aux-summary.txt"
python3 "$W/x20/scripts/inputs.py"
python3 "$W/x20/scripts/summarize.py"
python3 "$W/x20/scripts/collect.py"
