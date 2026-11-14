#!/bin/bash
W=/home/dombarker/project-offloads/future-version-20261111; D=$W/sc-x7gates; L=$W/sc-slot.lock
export CARGO_BUILD_JOBS=4
c=$1
for ph in "--no-sbf" "--sbf-only"; do
  flock $L bash -c "bash $D/memwait.sh; f=\$(df -BG --output=avail $W | tail -1 | tr -dc 0-9); echo \"\$(date -u +%FT%TZ) $c $ph free \${f}G\" >> $D/chain1.log; [ \$f -ge 45 ] || { echo STOP-disk >> $D/chain1.log; exit 4; }; bash $D/x7/bin/fv_emit_candidate.sh sc-x7gates/src-$c $c --ref frz-3d700effcabe $ph" > $D/launch-$c$ph.out 2>&1; echo "$c $ph exit $?" >> $D/chain1.log
done
echo done >> $D/chain1.log
