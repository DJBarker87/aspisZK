#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh or directly; light): a source tree under W/f3 whose crates/, programs/, tools/,
# Cargo.toml and Cargo.lock are exactly those of one commit, read as `git archive <commit> crates programs tools
# Cargo.toml Cargo.lock` from stdin (the pattern of W/fv_frz_tree.sh; the other workspace members from src-nx7).
# Usage: git archive ... | f3_tree_commit.sh <name> <commit>
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; N=$1; C=$2
test ! -e $F/$N || { echo "exists: $F/$N"; exit 2; }
T=$(mktemp -d $F/tree.XXXXXX); cat > $T/src.tar
cp -a $W/src-nx7 $F/$N
rm -rf $F/$N/crates $F/$N/programs $F/$N/tools $F/$N/Cargo.toml $F/$N/Cargo.lock $F/$N/FROZEN_*
tar xf $T/src.tar -C $F/$N
echo "$C" > $F/$N/FROZEN_COMMIT; sha256sum $T/src.tar | cut -d' ' -f1 > $F/$N/FROZEN_ARCHIVE_SHA256
( cd $F/$N && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ) > $F/$N/FROZEN_TREE_SHA256
rm -rf $T
echo "$N: commit $C, archive sha256 $(cat $F/$N/FROZEN_ARCHIVE_SHA256), files sha256 $(cat $F/$N/FROZEN_TREE_SHA256)"
