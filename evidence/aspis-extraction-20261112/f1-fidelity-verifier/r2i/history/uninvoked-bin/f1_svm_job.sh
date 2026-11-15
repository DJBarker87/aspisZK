#!/bin/bash
# F1 (round 2h rerun), one slot job (FV_CAP_G=4): build the deployed-ids verifier ELF from the tree of cf9838a697c
# (f1_sbf_build.sh), build f1_svm (rust/f1_svm.rs copied into the tree's tools/r1-cost-probe/src/bin/, its own
# Cargo.lock, --locked, own target directory), then run that ELF in LiteSVM on the 9 program-level fixtures.
# Usage: f1_svm_job.sh <run dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
RUN=$1; TREE=$W/f1/r2i/tree; FX=$W/f1/fixtures/program
mkdir -p $RUN
ST=$RUN/svm-steps.tsv
step() { local n=$1; shift; local t0=$(date +%s); "$@" > $RUN/$n.log 2>&1; local rc=$?; echo -e "$n\texit $rc\twall $(( $(date +%s) - t0 )) s" >> $ST; return $rc; }
step sbf-build bash $W/f1/r2i/bin/f1_sbf_build.sh $TREE $W/f1/target-sbf-cf98 $W/f1/out/sbf-cf98 || exit 1
cp $W/f1/r2i/rust/f1_svm.rs $TREE/tools/r1-cost-probe/src/bin/f1_svm.rs
( cd $TREE && sha256sum tools/r1-cost-probe/Cargo.lock tools/r1-cost-probe/src/bin/f1_svm.rs ) > $RUN/svm-source.sha256
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$W/f1/target-tools-cf98 CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4)
step svm-build bash -c "cd $TREE/tools/r1-cost-probe && taskset --cpu-list 0-3 env -i ${ENVV[*]} cargo +1.94.1 build --release --offline --locked --bin f1_svm" || exit 1
SVM=$W/f1/target-tools-cf98/release/f1_svm
ELF=$W/f1/out/sbf-cf98/artifacts/aspis_r1_cost_probe_program.so
sha256sum $SVM $ELF > $RUN/binaries.sha256
mkdir -p $RUN/program
for n in $(python3 -c "import json; print(' '.join(f['name'] for f in json.load(open('$FX/program-fixtures.json'))['fixtures']))"); do
  F1_CLOCK=$(cat $FX/$n.clock) /usr/bin/time -v -o $RUN/program/$n.svm.time taskset --cpu-list 0-3 $SVM $ELF $FX/$n.f1px $RUN/program/$n.svm.json > $RUN/program/$n.svm.log 2>&1
  echo -e "svm $n\texit $?" >> $ST
done
cat $ST $RUN/binaries.sha256
