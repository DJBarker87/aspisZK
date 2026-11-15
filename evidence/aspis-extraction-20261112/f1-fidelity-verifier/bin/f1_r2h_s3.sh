#!/bin/bash
# F1 round 2h rerun, stage S3, one slot job (FV_CAP_G=4): on the 14 inputs of fixtures/s3.list, every digest call of
# the emitted `one_tx.verify_unobserved` (one Lean process per input, F1_DIGESTS) against the host Rust at
# cf9838a697c, and the step values (f1run trace against the Rust test f1_trace appended to the copy of one_tx.rs in
# the tree tree-cf98-trace, its own target directory). Usage: f1_r2h_s3.sh <f1run> <run dir> <list>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
LEAN=$1; RUN=$2; LIST=$3
RUST=$W/f1/target-host-cf98/release/examples/f1_host
mkdir -p $RUN/trace-lean $RUN/trace-rust
ST=$RUN/s3-steps.tsv
ulimit -s unlimited 2>/dev/null || ulimit -s 4194304
t0=$(date +%s)
taskset --cpu-list 0-3 bash $W/f1/bin/f1_run2.sh $LEAN $RUST $RUN/digests verify $LIST digests > $RUN/digests.log 2>&1
echo -e "digests\texit $?\twall $(( $(date +%s) - t0 )) s" >> $ST
t0=$(date +%s)
taskset --cpu-list 0-3 /usr/bin/time -v -o $RUN/trace-lean.time $LEAN trace $LIST $RUN/trace-lean > $RUN/trace-lean.log 2>&1
echo -e "trace-lean\texit $?\twall $(( $(date +%s) - t0 )) s\tpeak_kb $(grep 'Maximum resident' $RUN/trace-lean.time | awk '{print $NF}')" >> $ST
t0=$(date +%s)
bash $W/f1/bin/f1_trace_rust2.sh $W/f1/tree-cf98-trace $W/f1/target-trace-cf98 $LIST $RUN/trace-rust > $RUN/trace-rust.log 2>&1
echo -e "trace-rust\texit $?\twall $(( $(date +%s) - t0 )) s" >> $ST
: > $RUN/trace-compare.tsv; : > $RUN/digest-compare.tsv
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
