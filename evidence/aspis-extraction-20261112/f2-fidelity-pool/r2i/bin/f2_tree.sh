#!/bin/bash
# F2 (tool record, not a proof): a source tree of one commit under W/f2, made as fv_frz_tree.sh makes one (the
# commit's crates/, programs/, tools/, Cargo.toml and Cargo.lock from the archive on stdin; everything else a build
# needs copied from W/src-cand1), but with its temporary files under W/f2.
# Usage: git archive <commit> crates programs tools Cargo.toml Cargo.lock | ssh host bash f2_tree.sh <name under W/f2> <commit>
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
N=$W/f2/r2i/$1; C=$2
test ! -e $N || { echo "exists: $N"; exit 2; }
T=$(mktemp -d $W/f2/r2i/tree-tmp.XXXXXX); cat > $T/src.tar
sha256sum $T/src.tar | cut -d' ' -f1 > $T/src.tar.sha256
cp -a $W/src-cand1 $N
rm -rf $N/crates $N/programs $N/tools $N/Cargo.toml $N/Cargo.lock
tar xf $T/src.tar -C $N
echo "$C" > $N/FROZEN_COMMIT; cp $T/src.tar.sha256 $N/FROZEN_ARCHIVE_SHA256
( cd $N && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ) > $N/FROZEN_TREE_SHA256
rm -rf $T
echo "$N: commit $C, archive sha256 $(cat $N/FROZEN_ARCHIVE_SHA256), files sha256 $(cat $N/FROZEN_TREE_SHA256), $(cd $N && find crates programs tools -type f | wc -l) files"
