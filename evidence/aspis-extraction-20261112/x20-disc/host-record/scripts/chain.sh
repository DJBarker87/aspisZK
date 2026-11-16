#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
while [ ! -f "$W/receipts/X20-native-01/exit" ]; do sleep 60; done
[ "$(cat "$W/receipts/X20-native-01/exit")" = 0 ]
bash "$W/fv_slot.sh" X20-audit-01 6000 python3 "$W/x20/scripts/run.py" audit
python3 "$W/x20/scripts/gates.py" inventory > "$W/x20/g-inventory.txt"
bash "$W/fv_slot.sh" X20-joint-01 6000 python3 "$W/x20/scripts/run.py" joint
python3 "$W/x20/scripts/gates.py" elab > "$W/x20/g-elab.txt"
echo done
