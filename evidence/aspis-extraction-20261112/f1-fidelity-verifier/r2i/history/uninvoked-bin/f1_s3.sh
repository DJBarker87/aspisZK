#!/bin/bash
# F1 stage S3, one slot job: intermediate values on a fixture list.
#  1. every digest call (parts and output) of `one_tx.verify_unobserved`: the emitted Lean at `SolanaDigest`
#     (realised `hashv`) and the host Rust with a recording SHA-256 `Digest32` (f1_host verify ... <dir>);
#  2. the step values of `verify_hooked` and `final_sumcheck_checks`: `f1run trace` (pkg/F1/Trace.lean) and the
#     Rust test `f1_trace` (rust/f1_trace.rs, appended to this lane's copy of one_tx.rs only).
# Runs INSIDE an fv_slot.sh scope.
# Usage: f1_s3.sh <f1run> <run dir> <fixture list>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
LEAN=$1; RUN=$2; LIST=$3
RUST=$W/f1/target-host/release/examples/f1_host
mkdir -p $RUN/trace-lean $RUN/trace-rust
ST=$RUN/s3-steps.tsv
ulimit -s unlimited 2>/dev/null || ulimit -s 4194304
t0=$(date +%s)
taskset --cpu-list 0-3 bash $W/f1/r2i/bin/f1_run.sh $LEAN $RUST $RUN/digests verify $LIST digests > $RUN/digests.log 2>&1
echo -e "digests\texit $?\twall $(( $(date +%s) - t0 )) s" >> $ST
t0=$(date +%s)
taskset --cpu-list 0-3 /usr/bin/time -v -o $RUN/trace-lean.time $LEAN trace $LIST $RUN/trace-lean > $RUN/trace-lean.log 2>&1
echo -e "trace-lean\texit $?\twall $(( $(date +%s) - t0 )) s\tpeak_kb $(grep 'Maximum resident' $RUN/trace-lean.time | awk '{print $NF}')" >> $ST
t0=$(date +%s)
bash $W/f1/r2i/bin/f1_trace_rust.sh $W/f1/tree-trace $W/f1/target-trace $LIST $RUN/trace-rust > $RUN/trace-rust.log 2>&1
echo -e "trace-rust\texit $?\twall $(( $(date +%s) - t0 )) s" >> $ST
for f in $RUN/trace-lean/*.trace; do
  n=$(basename $f)
  if cmp -s $f $RUN/trace-rust/$n; then echo -e "$n\tidentical\t$(wc -l < $f) lines" >> $RUN/trace-compare.tsv
  else echo -e "$n\tDIFFERENT" >> $RUN/trace-compare.tsv; diff $f $RUN/trace-rust/$n | head -20 >> $RUN/trace-diff.txt; fi
done
for f in $RUN/digests/digests-lean/*.digests; do
  n=$(basename $f)
  if cmp -s $f $RUN/digests/digests-rust/$n; then echo -e "$n\tidentical\t$(wc -l < $f) calls\t$(sha256sum < $f | cut -c1-16)" >> $RUN/digest-compare.tsv
  else echo -e "$n\tDIFFERENT" >> $RUN/digest-compare.tsv; fi
done
cat $ST $RUN/trace-compare.tsv $RUN/digest-compare.tsv
