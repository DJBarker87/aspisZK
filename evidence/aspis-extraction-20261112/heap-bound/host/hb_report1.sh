#!/bin/bash
# Status: target not yet established
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
python3 "$W/hb/bin/hb_summarize.py" "$W/hb" runs/replays runs/native
head -n 4 "$W/hb/runs/native/native-withdrawal-000.rust" | cut -c1-200
python3 "$W/hb/bin/hb_worst.py"
