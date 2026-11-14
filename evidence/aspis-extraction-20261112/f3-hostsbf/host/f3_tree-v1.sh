#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): the two patched source trees under W/f3.
#   src-f3      = src-nx7 (aspis-next 0e08c52c3ca, checked by its files hash) + f3-instrument.patch
#   src-f3plant = src-f3 + f3-plant.patch (a host-only change in the merged Merkle traversal, for the check that
#                 the comparison fires)
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3
test ! -e $F/src-f3 || { echo "exists: $F/src-f3"; exit 2; }
test "$(cat $W/src-nx7/FROZEN_COMMIT)" = 0e08c52c3cae9d36492460f6e6586d86fab358dd
cp -a $W/src-nx7 $F/src-f3
tree_hash() { ( cd $1 && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ); }
got=$(tree_hash $F/src-f3)
test "$got" = "$(cat $W/src-nx7/FROZEN_TREE_SHA256)" || { echo "copy differs from src-nx7: $got"; exit 3; }
echo "src-f3 before patch: files sha256 $got = src-nx7 FROZEN_TREE_SHA256 (commit $(cat $W/src-nx7/FROZEN_COMMIT), archive $(cat $W/src-nx7/FROZEN_ARCHIVE_SHA256))"
( cd $F/src-f3 && patch -p1 --no-backup-if-mismatch < $F/bin/f3-instrument.patch )
echo "src-f3 after f3-instrument.patch ($(sha256sum < $F/bin/f3-instrument.patch | cut -d' ' -f1)): files sha256 $(tree_hash $F/src-f3)"
cp -a $F/src-f3 $F/src-f3plant
( cd $F/src-f3plant && patch -p1 --no-backup-if-mismatch < $F/bin/f3-plant.patch )
echo "src-f3plant after f3-plant.patch ($(sha256sum < $F/bin/f3-plant.patch | cut -d' ' -f1)): files sha256 $(tree_hash $F/src-f3plant)"
