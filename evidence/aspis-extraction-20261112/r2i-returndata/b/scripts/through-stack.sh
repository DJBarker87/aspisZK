#!/bin/bash
# Status: target not yet established. Stop immediately on any failed step.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-tree-1 600 bash "$B/bin/fv_frz_tree.sh" r2ib/src-d634ff96a62 d634ff96a62 < "$B/source-d634ff96a62.tar" > "$B/results/tree.log" 2>&1
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-native-1 1800 bash "$B/bin/native.sh" > "$B/results/native.log" 2>&1
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-measurement-1 1800 bash "$B/bin/fv_frz_build.sh" measurement-d634ff96a62 r2ib/src-d634ff96a62 aspis 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > "$B/results/builds-1/measurement.log" 2>&1
rm -rf "$B/target/sbf-frz-r2ib"
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-deployable-1 1800 bash "$B/bin/fv_frz_build.sh" deployable-d634ff96a62 r2ib/src-d634ff96a62 aspis 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > "$B/results/builds-1/deployable.log" 2>&1
rm -rf "$B/target/sbf-frz-r2ib"
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-pool-1 1800 bash "$B/bin/fv_pool_build.sh" pool-d634ff96a62 r2ib/src-d634ff96a62 > "$B/results/builds-1/pool.log" 2>&1
rm -rf "$B/target/sbf-pool-r2ib"
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-stack-1 120 bash "$B/bin/r2i_stack_final.sh" > "$B/results/stack.log" 2>&1
printf '0\n' > "$B/through-stack.done.new"
mv "$B/through-stack.done.new" "$B/through-stack.done"
