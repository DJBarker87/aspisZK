#!/bin/bash
# V2G review: run the planted review tests (and, optionally, the round lane's own x2g tests) in one scratch tree,
# with that tree's OWN cargo target directory (cargo keys path-dependency artifacts by workspace-relative path, so a
# shared target directory lets one tree reuse another tree's compiled crate when its sources are older).
# Usage: run_tree.sh <tree root> <target dir> <out dir> <debug|release> <test filter>
set -u
T=$1; TD=$2; O=$3; P=$4; FILT=$5
F=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
R=""; [ "$P" = release ] && R=--release
mkdir -p $O
cd $T
( git rev-parse HEAD; git status --short; git diff | shasum -a 256 ) > $O/tree-state-$P.txt
V2G_OUT=$O CARGO_TARGET_DIR=$TD /usr/bin/time -l cargo test $R -p aspis-pool --lib --features $F --offline --locked -j 4 "$FILT" -- --test-threads=1 --nocapture > $O/test-$P.log 2>&1
rc=$?
echo $rc > $O/exit-$P
D=$TD/$([ "$P" = release ] && echo release || echo debug)/deps
( shasum -a 256 $D/aspis_pool-* 2>/dev/null | grep -v '\.d$\|\.o$' ; shasum -a 256 $D/libaspis_statement-*.rlib ) > $O/artifacts-$P.txt
echo "rc=$rc $(grep 'test result' $O/test-$P.log)"
