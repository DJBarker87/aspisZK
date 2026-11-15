#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): <name> = src-nx7 (aspis-next 0e08c52c3ca, checked by its files hash) +
# f3-instrument.patch; <name>plant = <name> + the given plant patch.
# Usage: f3_tree2.sh <name> <plant patch file name in W/f3/bin>
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; N=$1; PL=$2
test ! -e $F/$N || { echo "exists: $F/$N"; exit 2; }
test "$(cat $W/src-nx7/FROZEN_COMMIT)" = 0e08c52c3cae9d36492460f6e6586d86fab358dd
cp -a $W/src-nx7 $F/$N
tree_hash() { ( cd $1 && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ); }
got=$(tree_hash $F/$N)
test "$got" = "$(cat $W/src-nx7/FROZEN_TREE_SHA256)" || { echo "copy differs from src-nx7: $got"; exit 3; }
echo "$N before patch: files sha256 $got = src-nx7 FROZEN_TREE_SHA256 (commit $(cat $W/src-nx7/FROZEN_COMMIT), archive $(cat $W/src-nx7/FROZEN_ARCHIVE_SHA256))"
( cd $F/$N && patch -p1 --no-backup-if-mismatch < $F/bin/f3-instrument.patch )
echo "$N after f3-instrument.patch ($(sha256sum < $F/bin/f3-instrument.patch | cut -d' ' -f1)): files sha256 $(tree_hash $F/$N)"
cp -a $F/$N $F/${N}plant
( cd $F/${N}plant && patch -p1 --no-backup-if-mismatch < $F/bin/$PL )
echo "${N}plant after $PL ($(sha256sum < $F/bin/$PL | cut -d' ' -f1)): files sha256 $(tree_hash $F/${N}plant)"
