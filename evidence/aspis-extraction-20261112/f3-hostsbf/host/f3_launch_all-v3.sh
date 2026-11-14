#!/bin/bash
# Lane F3: one fv_slot.sh scope for f3_all.sh. Usage (nohup): f3_launch_all.sh <label> <tree> <sbf build suffix>
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3
bash $W/fv_slot.sh F3-all-$1 5400 bash $F/bin/f3_all.sh $1 $2 $3 > $F/all-$1.log 2>&1
touch $F/all-$1.done
