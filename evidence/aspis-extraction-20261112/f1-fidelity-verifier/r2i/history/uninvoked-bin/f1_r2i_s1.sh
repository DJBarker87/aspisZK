#!/bin/bash
# F1 round 2h rerun, stage S1 + program level, one slot job (default cap: native Lean compile of the emission):
# host Rust harness from the tree of cf9838a697c (own target directory), the F1 package against the round 2h
# emission (Types/Funs byte copies of W/r2h/x7/runs/r2h-f0b57a47776/verifier/aeneas/raw/AspisX1), link, self-test,
# the crafted-block scan test, the 9 program-level fixtures (Lean with digest recording, Rust).
# Usage: f1_r2i_s1.sh <build dir> <run dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; RUN=$2
RAW=$W/r2i/x7/runs/f75314f3394/verifier/aeneas/raw/AspisX1
ST=$D/s1-steps.tsv
step() { local n=$1; shift; local t0=$(date +%s); "$@" > $D/logs/s1-$n.log 2>&1; local rc=$?; echo -e "$n\texit $rc\twall $(( $(date +%s) - t0 )) s" >> $ST; return $rc; }
mkdir -p $D/logs
step rust-build bash $W/f1/r2i/bin/f1_rust_build.sh $W/f1/r2i/tree $W/f1/r2i/target-host f1_host aspis || exit 1
step compile bash $W/f1/r2i/bin/f1_compile2.sh $D $RAW all || { tail -40 $D/logs/s1-compile.log; exit 1; }
step link bash $W/f1/r2i/bin/f1_link.sh $D 1 || { tail -40 $D/logs/s1-link.log; exit 1; }
RUST=$W/f1/r2i/target-host/release/examples/f1_host
step selftest bash $W/f1/r2i/bin/f1_run2.sh $D/f1run $RUST $RUN/selftest selftest
step scan bash $W/f1/r2i/bin/f1_run2.sh $D/f1run $RUST $RUN/scan scan
NAMES=$(python3 -c "import json; print(' '.join(f['name'] for f in json.load(open('$W/f1/fixtures/program/program-fixtures.json'))['fixtures']))")
step program bash $W/f1/r2i/bin/f1_run2.sh $D/f1run $RUST $RUN/program program $W/f1/fixtures/program $NAMES
cat $ST
