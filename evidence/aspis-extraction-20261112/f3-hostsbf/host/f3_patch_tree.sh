#!/bin/bash
# Lane F3: <new> = copy of <base> (a tree under W/f3, or src-frz-a / src-nx7 under W) with the given patches of
# W/f3/bin applied in order. Prints the files sha256 before and after.
# Usage: f3_patch_tree.sh <base path> <new name> <patch>...
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; B=$1; N=$2; shift 2
test ! -e $F/$N || { echo "exists: $F/$N"; exit 2; }
tree_hash() { ( cd $1 && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ); }
cp -a $B $F/$N
echo "$N from $B: files sha256 $(tree_hash $F/$N) (commit $(cat $F/$N/FROZEN_COMMIT 2>/dev/null))"
for p in "$@"; do
  ( cd $F/$N && patch -p1 --no-backup-if-mismatch < $F/bin/$p )
  echo "$N after $p ($(sha256sum < $F/bin/$p | cut -d' ' -f1)): files sha256 $(tree_hash $F/$N)"
done
