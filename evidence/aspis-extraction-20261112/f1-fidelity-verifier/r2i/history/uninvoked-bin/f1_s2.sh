#!/bin/bash
# F1 stage S2 (verify level), one slot job: the emitted `one_tx.verify_unobserved` (Lean, native) and the host Rust
# on every verify-level fixture (the two re-packed PIN2 proofs and the 324 sampled mutants, written by f1_gen in
# F1-g1). The list is split into <par> parts run side by side (the slot has four cores).
# Runs INSIDE an fv_slot.sh scope. Usage: f1_s2.sh <f1run> <run dir> <par>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
LEAN=$1; RUN=$2; PAR=${3:-4}
RUST=$W/f1/target-host/release/examples/f1_host
FX=$W/f1/fixtures
mkdir -p $RUN
ST=$RUN/s2-steps.tsv
sha256sum $LEAN $RUST > $RUN/binaries.sha256
ls $FX/vfx/*.f1vx | sort > $RUN/verify-all.list
sha256sum $FX/vfx/*.f1vx > $RUN/vfx.sha256
split -n l/$PAR -d $RUN/verify-all.list $RUN/verify-part.
t0=$(date +%s)
for p in $RUN/verify-part.*; do
  taskset --cpu-list 0-3 bash $W/f1/r2i/bin/f1_run.sh $LEAN $RUST $RUN/v-$(basename $p) verify $p > $RUN/$(basename $p).log 2>&1 &
done
wait
echo -e "verify\twall $(( $(date +%s) - t0 )) s\tparts $PAR" >> $ST
cat $RUN/v-verify-part.*/verify-lean.jsonl > $RUN/verify-lean.jsonl
cat $RUN/v-verify-part.*/verify-rust.jsonl > $RUN/verify-rust.jsonl
cat $RUN/v-verify-part.*/run.tsv > $RUN/verify-run.tsv
cat $ST $RUN/verify-run.tsv
