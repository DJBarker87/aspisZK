#!/bin/bash
# Lane R2H chain (not itself in a scope): the ELF builds of the two round 2h commits, one fv_slot.sh scope each,
# memory cap 4 GiB (FV_CAP_G=4), sequential.
set -u
W=/home/dombarker/project-offloads/future-version-20261111; R=$W/r2h
cd $W
for L in c1:src-3f609822675 c2:src-f0b57a47776; do
  N=${L%%:*}; S=${L##*:}
  FV_CAP_G=4 bash fv_slot.sh R2H-$N-builds-1 3600 bash $R/bin/r2h_builds.sh $N $S; echo "R2H-$N-builds-1 exit $?"
  cat receipts/R2H-$N-builds-1/stdout.log
done
echo R2H-CHAIN-BUILDS-DONE
