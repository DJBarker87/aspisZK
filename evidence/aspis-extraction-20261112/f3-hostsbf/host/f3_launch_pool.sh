#!/bin/bash
# Lane F3, Pool: one fv_slot.sh scope for the tree (if absent) and f3_pool_all.sh.
# Usage (nohup): f3_launch_pool.sh <label> <tree> <plant patch>
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3
bash $W/fv_slot.sh F3-pool-$1 7200 bash -c "test -e $F/$2 || bash $F/bin/f3_tree2.sh $2 $3 > $F/tree-$2.log 2>&1 || exit 1; bash $F/bin/f3_pool_all.sh $1 $2" > $F/pool-$1.log 2>&1
touch $F/pool-$1.done
