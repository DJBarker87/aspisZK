#!/bin/bash
# Lane F3, deposit analysis: the trees, then jobs A and B in parallel (each its own fv_slot.sh scope), then job C.
# Usage (nohup): f3_launch_dep.sh <label>
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1
LOG=$F/dep-$L.log
bash $W/fv_slot.sh F3-d$L-trees 1800 bash $F/bin/f3_dep_trees.sh >> $LOG 2>&1 || { echo "trees FAILED" >> $LOG; touch $F/dep-$L.done; exit 1; }
( bash $W/fv_slot.sh F3-d$L-a 7200 bash $F/bin/f3_dep_a.sh $L >> $LOG 2>&1 ) &
( bash $W/fv_slot.sh F3-d$L-b 7200 bash $F/bin/f3_dep_b.sh $L >> $LOG 2>&1 ) &
wait
bash $W/fv_slot.sh F3-d$L-c 7200 bash $F/bin/f3_dep_c.sh $L >> $LOG 2>&1
touch $F/dep-$L.done
