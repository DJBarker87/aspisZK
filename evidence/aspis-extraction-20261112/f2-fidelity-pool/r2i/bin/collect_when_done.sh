#!/bin/bash
# Status: target not yet established. Wait only for own completed comparisons.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f2/r2i
while [ ! -f "$D/adversarial-runs.done" ]; do sleep 60; done
FV_CAP_G=2 bash "$W/fv_slot.sh" F2R-collect-1 1800 python3 -I "$D/bin/collect.py"
