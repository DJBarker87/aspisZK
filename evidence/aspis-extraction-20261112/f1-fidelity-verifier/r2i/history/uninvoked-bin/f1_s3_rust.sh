#!/bin/bash
# F1 stage S3, the Rust trace alone (after F1-s3a, whose Rust build failed: the verifier crate is no_std and the
# first test module lacked `extern crate std`), then the trace comparison. Runs INSIDE an fv_slot.sh scope.
# Usage: f1_s3_rust.sh <run dir of F1-s3a> <fixture list>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
RUN=$1; LIST=$2
ST=$RUN/s3-steps.tsv
rm -rf $RUN/trace-rust; mkdir -p $RUN/trace-rust
t0=$(date +%s)
bash $W/f1/r2i/bin/f1_trace_rust.sh $W/f1/tree-trace $W/f1/target-trace $LIST $RUN/trace-rust > $RUN/trace-rust-2.log 2>&1
echo -e "trace-rust-2\texit $?\twall $(( $(date +%s) - t0 )) s" >> $ST
: > $RUN/trace-compare.tsv; : > $RUN/trace-diff.txt
for f in $RUN/trace-lean/*.trace; do
  n=$(basename $f)
  if cmp -s $f $RUN/trace-rust/$n; then echo -e "$n\tidentical\t$(wc -l < $f) lines" >> $RUN/trace-compare.tsv
  else echo -e "$n\tDIFFERENT" >> $RUN/trace-compare.tsv; diff $f $RUN/trace-rust/$n | head -20 >> $RUN/trace-diff.txt; fi
done
cat $ST $RUN/trace-compare.tsv
