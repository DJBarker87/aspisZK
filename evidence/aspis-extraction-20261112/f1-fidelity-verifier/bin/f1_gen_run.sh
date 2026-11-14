#!/bin/bash
# F1: write the verify-level fixtures with f1_gen (runs INSIDE an fv_slot.sh scope). Usage: f1_gen_run.sh
set -u
W=/home/dombarker/project-offloads/future-version-20261111
FX=$W/f1/fixtures; GEN=$W/f1/target-gen/release/examples/f1_gen
mkdir -p $FX/vfx
sha256sum $GEN
for op in transfer withdrawal; do
  $GEN fixtures $FX/mut/$op-statement.bin $FX/mut/$op-proof-account.bin $op $FX/mut/mutant-sample.tsv $FX/vfx; echo "$op exit $?"
done
cat $FX/vfx/*-packed.sha256
grep "^#" $W/rounds/nx6/mutants-deployed.verdicts.txt
ls $FX/vfx/*.f1vx | wc -l
sha256sum $FX/vfx/*.f1vx > $FX/vfx.sha256
