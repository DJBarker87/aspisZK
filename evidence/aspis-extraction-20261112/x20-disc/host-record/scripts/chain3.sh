#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
while [ ! -f "$W/receipts/X20-audit-03/exit" ]; do sleep 60; done
[ "$(cat "$W/receipts/X20-audit-03/exit")" = 0 ]
python3 "$W/x20/scripts/gates.py" inventory > "$W/x20/g-inventory.txt"
bash "$W/fv_slot.sh" X20-joint-01 6000 python3 "$W/x20/scripts/run.py" joint
bash "$W/fv_slot.sh" X20-record-01 1800 bash "$W/x20/scripts/record.sh"
echo done
