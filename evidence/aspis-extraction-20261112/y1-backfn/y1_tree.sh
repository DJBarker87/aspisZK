#!/bin/bash
# Y1: W/fv_frz_tree.sh with the temporary directory under W/y1 (the original makes it directly under W). Makes a source
# tree whose crates/, programs/, tools/, Cargo.toml and Cargo.lock are exactly those of one commit (archive on stdin);
# everything else a build needs is copied from W/src-cand1, as in the original.
# Usage: git archive <commit> crates programs tools Cargo.toml Cargo.lock | ssh host bash y1_tree.sh <name under W> <commit>
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
N=$1; C=$2
case $N in y1/*) ;; *) echo "Y1 writes only under W/y1"; exit 2;; esac
test ! -e $W/$N || { echo "exists: $W/$N"; exit 2; }
mkdir -p $W/y1/tmp; T=$(mktemp -d $W/y1/tmp/tree.XXXXXX); cat > $T/src.tar
sha256sum $T/src.tar | cut -d' ' -f1 > $T/src.tar.sha256
mkdir -p $(dirname $W/$N); cp -a $W/src-cand1 $W/$N
rm -rf $W/$N/crates $W/$N/programs $W/$N/tools $W/$N/Cargo.toml $W/$N/Cargo.lock
tar xf $T/src.tar -C $W/$N
echo "$C" > $W/$N/FROZEN_COMMIT; cp $T/src.tar.sha256 $W/$N/FROZEN_ARCHIVE_SHA256
( cd $W/$N && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ) > $W/$N/FROZEN_TREE_SHA256
rm -rf $T
echo "$N: commit $C, archive sha256 $(cat $W/$N/FROZEN_ARCHIVE_SHA256), files sha256 $(cat $W/$N/FROZEN_TREE_SHA256), $(cd $W/$N && find crates programs tools -type f | wc -l) files"
