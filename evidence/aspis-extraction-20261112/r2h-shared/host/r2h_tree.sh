#!/bin/bash
# Lane R2H: W/fv_frz_tree.sh with every write under W/r2h (the tree and the temporary archive). Makes a source tree
# W/r2h/<name> whose crates/, programs/, tools/, Cargo.toml and Cargo.lock are exactly those of one commit, the rest
# (audit/, xtask/, docs/ members the workspace needs and the commit does not change) copied from W/src-cand1 (read).
# Usage: git archive <commit> crates programs tools Cargo.toml Cargo.lock | ssh host bash W/r2h/bin/r2h_tree.sh <name> <commit>
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; R=$W/r2h
N=$1; C=$2
test ! -e $R/$N || { echo "exists: $R/$N"; exit 2; }
T=$(mktemp -d $R/tree-tmp.XXXXXX); cat > $T/src.tar
sha256sum $T/src.tar | cut -d' ' -f1 > $T/src.tar.sha256
cp -a $W/src-cand1 $R/$N
rm -rf $R/$N/crates $R/$N/programs $R/$N/tools $R/$N/Cargo.toml $R/$N/Cargo.lock
tar xf $T/src.tar -C $R/$N
echo "$C" > $R/$N/FROZEN_COMMIT; cp $T/src.tar.sha256 $R/$N/FROZEN_ARCHIVE_SHA256
( cd $R/$N && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1 ) > $R/$N/FROZEN_TREE_SHA256
rm -rf $T
echo "$N: commit $C, archive sha256 $(cat $R/$N/FROZEN_ARCHIVE_SHA256), files sha256 $(cat $R/$N/FROZEN_TREE_SHA256), $(cd $R/$N && find crates programs tools -type f | wc -l) files"
