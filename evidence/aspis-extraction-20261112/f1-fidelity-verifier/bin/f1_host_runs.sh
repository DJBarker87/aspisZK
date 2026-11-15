#!/bin/bash
# F1: the host Rust runs alone (f1_host at the deployed configuration): self-test, the 9 program-level fixtures,
# the 326 verify-level fixtures. Runs INSIDE an fv_slot.sh scope. Usage: f1_host_runs.sh <run dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
RUN=$1; RUST=$W/f1/target-host/release/examples/f1_host; FX=$W/f1/fixtures
mkdir -p $RUN/program
sha256sum $RUST > $RUN/binary.sha256
/usr/bin/time -v -o $RUN/selftest-rust.time $RUST selftest $RUN/selftest-rust.txt > $RUN/selftest-rust.log 2>&1; echo "selftest exit $?" >> $RUN/run.tsv
for n in $(python3 -c "import json; print(' '.join(f['name'] for f in json.load(open('$FX/program/program-fixtures.json'))['fixtures']))"); do
  F1_CLOCK=$(cat $FX/program/$n.clock) /usr/bin/time -v -o $RUN/program/$n.rust.time $RUST program $RUN/program/$n.rust.json $FX/program/$n.f1px > $RUN/program/$n.rust.stdout 2> $RUN/program/$n.rust.err
  echo "program $n exit $? wall $(grep Elapsed $RUN/program/$n.rust.time | awk '{print $NF}')" >> $RUN/run.tsv
done
ls $FX/vfx/*.f1vx | sort > $RUN/verify-all.list
/usr/bin/time -v -o $RUN/verify-rust.time $RUST verify $RUN/verify-all.list $RUN/verify-rust.jsonl > $RUN/verify-rust.log 2>&1
echo "verify exit $? wall $(grep Elapsed $RUN/verify-rust.time | awk '{print $NF}') peak_kb $(grep 'Maximum resident' $RUN/verify-rust.time | awk '{print $NF}')" >> $RUN/run.tsv
cat $RUN/run.tsv
