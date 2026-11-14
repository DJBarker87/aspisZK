#!/bin/bash
# Lane F3 chain 1: trees, then the four builds (two at a time, each in its own fv_slot.sh scope).
# Usage (nohup): f3_chain1.sh <suffix> <tree name>   attempts F3-<step>-<suffix>
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; X=$1; S=$2
L=$F/chain1-$X.log
echo "$(date -u +%FT%TZ) start" >> $L
if [ ! -e $F/$S ]; then
  bash $W/fv_slot.sh F3-tree-$X 1200 bash $F/bin/f3_tree.sh $S >> $L 2>&1 || { echo "tree FAILED" >> $L; touch $F/chain1-$X.done; exit 1; }
fi
( bash $W/fv_slot.sh F3-sbfdep-$X 1800 bash $F/bin/f3_build_sbf.sh F3-sbfdep-$X $S aspis >> $L 2>&1
  bash $W/fv_slot.sh F3-sbfins-$X 1800 bash $F/bin/f3_build_sbf.sh F3-sbfins-$X $S aspis,f3-digest-log >> $L 2>&1 ) &
( bash $W/fv_slot.sh F3-host-$X 1800 bash $F/bin/f3_build_host.sh F3-host-$X $S >> $L 2>&1
  bash $W/fv_slot.sh F3-tools-$X 3600 bash $F/bin/f3_build_tools.sh F3-tools-$X $S >> $L 2>&1 ) &
wait
echo "$(date -u +%FT%TZ) end" >> $L
touch $F/chain1-$X.done
