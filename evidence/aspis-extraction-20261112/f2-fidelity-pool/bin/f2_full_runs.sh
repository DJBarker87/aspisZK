#!/bin/bash
# F2 (tool record, not a proof): the run part of f2_full.sh again in an existing run directory, with a recompiled
# package (steps 2, 3, 6, 7, 8; the fixtures of step 5 reused): for a driver change that does not touch the fixtures.
# Usage: f2_full_runs.sh <label> <run dir> <raw emission dir> <package dir> <suffix>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
L=$1; D=$2; RAW=$3; PKG=$4; X=$5
note() { echo "$(date -u +%FT%TZ) $*" >> $D/chain.txt; }
note "runs-$X: package $PKG recompiled into build-$X; fixtures of the gen step reused"
python3 -I $W/f2/bin/f2_sigcheck.py $RAW $PKG/AspisX2 > $D/sigcheck-$X.txt; rc=$?; note "sigcheck-$X exit $rc"; [ $rc = 0 ] || exit 1
bash $W/fv_slot.sh F2-$L-compile-$X 3600 bash $W/f2/bin/f2_compile.sh $PKG $RAW $D/build-$X; rc=$?; note "compile-$X exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=4 bash $W/fv_slot.sh F2-$L-link-$X 3600 bash $W/f2/bin/f2_link.sh $D/build-$X $W/f2/obj-closure $D/build-$X/f2run 2; rc=$?; note "link-$X exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=2 bash $W/fv_slot.sh F2-$L-unit-$X 1800 bash $W/f2/bin/f2_unit_run.sh $D/build-$X/f2run $D/unit $D/run-unit-$X; rc=$?; note "unit-$X exit $rc"; [ $rc = 0 ] || exit 1
FV_CAP_G=2 bash $W/fv_slot.sh F2-$L-s1-$X 1800 bash $W/f2/bin/f2_run.sh $D/build-$X/f2run $D/fx $D/run-s1-$X pool-initialize; rc=$?; note "s1-$X exit $rc"; [ $rc = 0 ] || exit 1
ALL=$( (ls $D/specs/gen; ls $D/specs/fix; ls $D/specs/extra; ls $D/specs/worst; ls $D/specs/seq) | sed 's/\.spec\.json$//' | grep -vx pool-initialize | paste -sd,)
F2_STOP=1 FV_CAP_G=2 bash $W/fv_slot.sh F2-$L-s2-$X 7200 bash $W/f2/bin/f2_run.sh $D/build-$X/f2run $D/fx $D/run-s2-$X "$ALL"; rc=$?; note "s2-$X exit $rc"
touch $D/done-$X
