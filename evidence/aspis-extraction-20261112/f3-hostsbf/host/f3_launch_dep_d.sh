#!/bin/bash
# Lane F3, deposit analysis: job D in its own fv_slot.sh scope. Usage (nohup): f3_launch_dep_d.sh <label>
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1
bash $W/fv_slot.sh F3-d$L-d 3600 bash $F/bin/f3_dep_d.sh $L >> $F/dep-$L.log 2>&1
touch $F/dep-$L-d.done
