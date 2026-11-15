#!/bin/bash
# F1 round 2h rerun, stage S2 verify level, one slot job (FV_CAP_G=4; the earlier run peaked at 117 MB): the emitted
# `one_tx.verify_unobserved` (Lean, f1run of build b3) and the host Rust at cf9838a697c on the 326 verify-level
# fixtures, the Lean list in <par> parts on the slot's cores; then the Rust run again recording every digest call,
# and the scan-branch classification of every input from those lists (f1_scan_classify.py).
# Usage: f1_r2i_s2.sh <f1run> <run dir> <par>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
LEAN=$1; RUN=$2; PAR=${3:-4}
RUST=$W/f1/r2i/target-host/release/examples/f1_host
FX=$W/f1/fixtures
mkdir -p $RUN
ST=$RUN/s2-steps.tsv
sha256sum $LEAN $RUST > $RUN/binaries.sha256
ls $FX/vfx/*.f1vx | sort > $RUN/verify-all.list
sha256sum $FX/vfx/*.f1vx > $RUN/vfx.sha256
split -n l/$PAR -d $RUN/verify-all.list $RUN/verify-part.
t0=$(date +%s)
for p in $RUN/verify-part.*; do
  taskset --cpu-list 0-3 bash $W/f1/r2i/bin/f1_run2.sh $LEAN $RUST $RUN/v-$(basename $p) verify $p > $RUN/$(basename $p).log 2>&1 &
done
wait
echo -e "verify\twall $(( $(date +%s) - t0 )) s\tparts $PAR" >> $ST
cat $RUN/v-verify-part.*/verify-lean.jsonl > $RUN/verify-lean.jsonl
cat $RUN/v-verify-part.*/verify-rust.jsonl > $RUN/verify-rust.jsonl
cat $RUN/v-verify-part.*/run.tsv > $RUN/verify-run.tsv
mkdir -p $RUN/rust-digests
t0=$(date +%s)
taskset --cpu-list 0-3 $RUST verify $RUN/verify-all.list $RUN/verify-rust-digests.jsonl $RUN/rust-digests > $RUN/rust-digests.log 2>&1
echo -e "rust-digests\texit $?\twall $(( $(date +%s) - t0 )) s" >> $ST
python3 -I $W/f1/r2i/bin/f1_scan_classify.py $RUN/rust-digests/*.digests > $RUN/scan-classify.tsv
echo -e "classify\texit $?" >> $ST
du -sh $RUN/rust-digests >> $ST
cat $ST
