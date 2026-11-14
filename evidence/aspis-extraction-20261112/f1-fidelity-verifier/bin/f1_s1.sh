#!/bin/bash
# F1 stage S1, one slot job: compile the F1 package (the emitted Types/Funs byte-copied, unedited), build the native
# executable, then run the external self-test and the first recorded accepted payment (transfer-settle).
# Each step's exit, wall and peak memory go to <build>/s1-steps.tsv. Runs INSIDE an fv_slot.sh scope.
# Usage: f1_s1.sh <build dir> <emission label> <run dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; LABEL=$2; RUN=$3
ST=$D/s1-steps.tsv
step() { local n=$1; shift; local t0=$(date +%s); "$@" > $D/logs/s1-$n.log 2>&1; local rc=$?; echo -e "$n\texit $rc\twall $(( $(date +%s) - t0 )) s" >> $ST; return $rc; }
mkdir -p $D/logs
step compile bash $W/f1/bin/f1_compile.sh $D $LABEL all || { tail -40 $D/logs/s1-compile.log; exit 1; }
step link bash $W/f1/bin/f1_link.sh $D 1 || { tail -40 $D/logs/s1-link.log; exit 1; }
RUST=$W/f1/target-host/release/examples/f1_host
step selftest bash $W/f1/bin/f1_run.sh $D/f1run $RUST $RUN/selftest selftest
step transfer-settle bash $W/f1/bin/f1_run.sh $D/f1run $RUST $RUN/program program $W/f1/fixtures/program transfer-settle
cat $ST
