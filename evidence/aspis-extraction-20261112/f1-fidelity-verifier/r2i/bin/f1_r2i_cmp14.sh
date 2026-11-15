#!/bin/bash
# Status: target not yet established. Credit raw cmp only after its dedicated plants have exited successfully.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f1/r2i; R=$D/runs/s3
sha256sum "$0"
test "$(cat $W/receipts/F1R-s3plants-1/exit)" = 0
d=0; t=0
for f in $R/digests/digests-lean/*.digests; do
 n=$(basename "$f")
 cmp -s "$f" $R/digests/digests-rust/$n
 cmp -s "$f" $W/f1/runs/r2h-s3/digests/digests-lean/$n
 d=$((d+1))
done
for f in $R/trace-lean/*.trace; do
 n=$(basename "$f")
 cmp -s "$f" $R/trace-rust/$n
 cmp -s "$f" $W/f1/runs/r2h-s3/trace-lean/$n
 t=$((t+1))
done
test "$d" = 14; test "$t" = 14
echo "REAL cmp after dedicated plants: $d digest lists and $t traces identical to Rust and r2h"
echo 'Status: target not yet established'
