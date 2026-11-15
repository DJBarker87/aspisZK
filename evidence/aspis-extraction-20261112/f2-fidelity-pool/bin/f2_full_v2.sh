#!/bin/bash
# F2 (tool record, not a proof): the whole fidelity run on one emission, one command. Version 2: the generators are
# built by f2_tools_build_v2.sh (the deposit sequence at the real compute limit unless F2_SEQ_RAISED_LIMIT is set). Each step is one fv_slot.sh scope
# (caps: the native Lean compile at the default 8 GiB; builds and links FV_CAP_G=4; generation and runs FV_CAP_G=2);
# the chain stops at the first failing step or the first disagreement.
#   1 signature check of the package's externals against the emission's templates
#   2 compile the package (the emitted Types.lean and Funs.lean as byte copies), 3 link (closure objects reused)
#   4 generators and reference tools from the source tree, 5 every fixture and its Rust outcome (f2_gen_all.sh)
#   6 the boundary unit tests, 7 S1 (recorded Aspis pool-initialize), 8 every other Pool fixture, stopping at a difference
# Usage: f2_full.sh <label> <raw emission dir> <pool.so> <source tree> <package dir> <verifier for worst> <revision>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
L=$1; RAW=$2; POOL=$3; TREE=$4; PKG=$5; VMEAS=$6; REV=$7
D=$W/f2/full-$L
test ! -e $D || { echo "exists: $D"; exit 2; }
mkdir -p $D
note() { echo "$(date -u +%FT%TZ) $*" >> $D/chain.txt; }
note "label $L raw $RAW pool $(sha256sum $POOL | cut -c1-64) tree $TREE ($(cat $TREE/FROZEN_COMMIT 2>/dev/null)) pkg $PKG revision $REV"
python3 -I $W/f2/bin/f2_sigcheck.py $RAW $PKG/AspisX2 > $D/sigcheck.txt; rc=$?; note "sigcheck exit $rc"; [ $rc = 0 ] || exit 1
bash $W/fv_slot.sh F2-$L-compile 3600 bash $W/f2/bin/f2_compile.sh $PKG $RAW $D/build; rc=$?; note "compile exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=4 bash $W/fv_slot.sh F2-$L-link 3600 bash $W/f2/bin/f2_link.sh $D/build $W/f2/obj-closure $D/build/f2run 2; rc=$?; note "link exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=4 bash $W/fv_slot.sh F2-$L-tools 5400 bash $W/f2/bin/f2_tools_build_v2.sh $TREE $W/f2/src-$L $W/f2/target-$L $D/bin; rc=$?; note "tools exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=2 bash $W/fv_slot.sh F2-$L-gen 3600 bash $W/f2/bin/f2_gen_all.sh $D $D/bin $POOL $VMEAS $REV; rc=$?; note "gen exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=2 bash $W/fv_slot.sh F2-$L-unit 1800 bash $W/f2/bin/f2_unit_run.sh $D/build/f2run $D/unit $D/run-unit; rc=$?; note "unit exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=2 bash $W/fv_slot.sh F2-$L-s1 1800 bash $W/f2/bin/f2_run.sh $D/build/f2run $D/fx $D/run-s1 pool-initialize; rc=$?; note "s1 exit $rc"; [ $rc = 0 ] || exit 1
ALL=$( (ls $D/specs/gen; ls $D/specs/fix; ls $D/specs/extra; ls $D/specs/worst; ls $D/specs/seq) | sed 's/\.spec\.json$//' | grep -vx pool-initialize | paste -sd,)
F2_STOP=1 FV_CAP_G=2 bash $W/fv_slot.sh F2-$L-s2 7200 bash $W/f2/bin/f2_run.sh $D/build/f2run $D/fx $D/run-s2 "$ALL"; rc=$?; note "s2 exit $rc"
touch $D/done
