#!/bin/bash
W=/home/dombarker/project-offloads/future-version-20261111; D=$W/sc-x7gates; L=$W/sc-slot.lock
export CARGO_BUILD_JOBS=4
flock $L bash -c "bash $D/memwait.sh; f=\$(df -BG --output=avail $W | tail -1 | tr -dc 0-9); echo \"\$(date -u +%FT%TZ) plant free \${f}G\" >> $D/chain2.log; [ \$f -ge 45 ] || { echo STOP-disk >> $D/chain2.log; exit 4; }; bash $W/fv_slot.sh SCX7-plant-1 3600 python3 $D/plant_job.py" > $D/launch-plant.out 2>&1; echo "plant exit $?" >> $D/chain2.log
