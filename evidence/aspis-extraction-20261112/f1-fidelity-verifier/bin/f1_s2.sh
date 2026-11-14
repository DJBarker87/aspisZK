#!/bin/bash
# F1 stage S2, one slot job: write the verify-level fixtures (f1_gen: re-pack the two recorded PIN2 proofs, apply the
# sampled mutants), then run the emitted Lean and the host Rust on every program-level fixture and every
# verify-level fixture. The verify list is split into <par> parts run side by side (the slot has four cores).
# Runs INSIDE an fv_slot.sh scope.
# Usage: f1_s2.sh <f1run> <run dir> <par>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
LEAN=$1; RUN=$2; PAR=${3:-4}
RUST=$W/f1/target-host/release/examples/f1_host
GEN=$W/f1/target-gen/release/examples/f1_gen
FX=$W/f1/fixtures
mkdir -p $RUN $FX/vfx
ST=$RUN/s2-steps.tsv
# 1 verify-level fixtures
if [ ! -f $FX/vfx/withdrawal-none.f1vx ]; then
  for op in transfer withdrawal; do
    $GEN fixtures $FX/mut/$op-statement.bin $FX/mut/$op-proof-account.bin $op $FX/mut/mutant-sample.tsv $FX/vfx >> $RUN/gen.log 2>&1
    echo -e "gen-$op\texit $?" >> $ST
  done
fi
cat $FX/vfx/*-packed.sha256 >> $RUN/gen.log
ls $FX/vfx/*.f1vx | sort > $RUN/verify-all.list
sha256sum $FX/vfx/*.f1vx > $RUN/vfx.sha256
# 2 program-level fixtures, every recorded verifier invocation
NAMES=$(python3 -c "import json; print(' '.join(f['name'] for f in json.load(open('$FX/program/program-fixtures.json'))['fixtures']))")
t0=$(date +%s)
bash $W/f1/bin/f1_run.sh $LEAN $RUST $RUN/program program $FX/program $NAMES > $RUN/program.log 2>&1
echo -e "program\texit $?\twall $(( $(date +%s) - t0 )) s" >> $ST
# 3 verify-level fixtures, in PAR parts
split -n l/$PAR -d $RUN/verify-all.list $RUN/verify-part.
t0=$(date +%s)
for p in $RUN/verify-part.*; do
  bash $W/f1/bin/f1_run.sh $LEAN $RUST $RUN/v-$(basename $p) verify $p > $RUN/$(basename $p).log 2>&1 &
done
wait
echo -e "verify\twall $(( $(date +%s) - t0 )) s" >> $ST
cat $RUN/v-verify-part.*/verify-lean.jsonl > $RUN/verify-lean.jsonl
cat $RUN/v-verify-part.*/verify-rust.jsonl > $RUN/verify-rust.jsonl
cat $RUN/v-verify-part.*/run.tsv > $RUN/verify-run.tsv
cat $ST
