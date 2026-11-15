#!/bin/bash
# Status: target not yet established. Time expected in six measurement-only SBF builds.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-heap-sources-1 600 bash "$B/bin/heap_sources.sh" > "$B/results/heap-sources.log" 2>&1
for name in base round2i current; do
 for kind in deploy measurement; do
  pool=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1
  test "$kind" != measurement || pool=37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt
  df -h "$W" > "$B/results/heap-$name-$kind-disk.txt"
  FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-heap-$name-$kind-1 1800 bash "$B/bin/fv_frz_build.sh" heap-$name-$kind r2ib/src-heap-$name aspis "$pool" 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > "$B/results/heap-$name-$kind-build.log" 2>&1
  rm -rf "$B/target/sbf-frz-r2ib"
 done
done
printf '0\n' > "$B/heap-builds.done.new"
mv "$B/heap-builds.done.new" "$B/heap-builds.done"
