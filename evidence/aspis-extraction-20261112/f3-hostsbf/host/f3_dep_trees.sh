#!/bin/bash
# Lane F3, deposit analysis (runs INSIDE fv_slot.sh): the patched trees from src-hd0 (cfcb11d3f2a, made by
# f3_tree_commit.sh) and from the frozen tree W/src-frz-a (3d700effcab).
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; B=$F/bin
test "$(cat $F/src-hd0/FROZEN_COMMIT)" = cfcb11d3f2a752bddd83d28fc5c0fe77f2b52d8d
test "$(cat $W/src-frz-a/FROZEN_COMMIT)" = 3d700effcabe1dbf2d3ceaa3aaa469fcdfb955de
tree_hash() { ( cd $1 && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ); }
test "$(tree_hash $W/src-frz-a)" = "$(cat $W/src-frz-a/FROZEN_TREE_SHA256)"
echo "src-frz-a: commit 3d700effcab, archive $(cat $W/src-frz-a/FROZEN_ARCHIVE_SHA256), files $(cat $W/src-frz-a/FROZEN_TREE_SHA256) (rechecked)"
bash $B/f3_patch_tree.sh $F/src-hd0 src-hd f3-instrument.patch f3-analysis.patch
bash $B/f3_patch_tree.sh $F/src-hd src-p1 proto-p1.patch
bash $B/f3_patch_tree.sh $F/src-p1 src-p2 proto-p2.patch
bash $B/f3_patch_tree.sh $W/src-frz-a src-fz frozen-instrument.patch
