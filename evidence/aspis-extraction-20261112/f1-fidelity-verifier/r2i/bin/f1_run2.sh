#!/bin/bash
# F1: run the native Lean executable and the host Rust harness on the fixtures. Runs INSIDE an fv_slot.sh scope.
# The stack limit is raised for the Lean executable (the emitted loops recurse through the Aeneas `loop`
# combinator, one native frame chain per iteration); memory stays under the scope's cap.
# f1_run2.sh (round 2h rerun): as f1_run.sh, plus `scan`, and the Lean program runs record their digest calls
# (F1_DIGESTS=1; the F1REC digest lines are also written to <name>.lean.digests).
# Usage: f1_run2.sh <f1run> <f1_host> <out dir> program <fixture dir> <name>...
#        f1_run2.sh <f1run> <f1_host> <out dir> scan
#        f1_run.sh <f1run> <f1_host> <out dir> verify <list> [digests]
#        f1_run.sh <f1run> <f1_host> <out dir> selftest
set -u
LEAN=$1; RUST=$2; OUT=$3; MODE=$4; shift 4
mkdir -p $OUT
ulimit -s unlimited 2>/dev/null || ulimit -s 4194304
echo "stack $(ulimit -s)" > $OUT/run-env.txt
sha256sum $LEAN $RUST >> $OUT/run-env.txt
case $MODE in
  selftest)
    /usr/bin/time -v -o $OUT/selftest-lean.time $LEAN selftest $OUT/selftest-lean.txt > $OUT/selftest-lean.log 2>&1; echo "lean selftest exit $?" >> $OUT/run.tsv
    /usr/bin/time -v -o $OUT/selftest-rust.time $RUST selftest $OUT/selftest-rust.txt > $OUT/selftest-rust.log 2>&1; echo "rust selftest exit $?" >> $OUT/run.tsv
    ;;
  scan)
    $LEAN scan $OUT/scan-lean.txt > $OUT/scan-lean.log 2>&1; echo "lean scan exit $?" >> $OUT/run.tsv
    $RUST scan $OUT/scan-rust.txt > $OUT/scan-rust.log 2>&1; echo "rust scan exit $?" >> $OUT/run.tsv
    ;;
  program)
    FX=$1; shift
    for n in "$@"; do
      clk=$(cat $FX/$n.clock)
      F1_DIGESTS=1 F1_CLOCK=$clk /usr/bin/time -v -o $OUT/$n.lean.time $LEAN program $FX/$n.f1px > $OUT/$n.lean.json 2> $OUT/$n.lean.err
      grep '^F1REC	digest	' $OUT/$n.lean.err | cut -f3- > $OUT/$n.lean.digests
      echo "lean $n exit $? peak_kb $(grep 'Maximum resident' $OUT/$n.lean.time | awk '{print $NF}') wall $(grep Elapsed $OUT/$n.lean.time | awk '{print $NF}')" >> $OUT/run.tsv
      F1_CLOCK=$clk /usr/bin/time -v -o $OUT/$n.rust.time $RUST program $OUT/$n.rust.json $FX/$n.f1px > $OUT/$n.rust.stdout 2> $OUT/$n.rust.err
      echo "rust $n exit $? peak_kb $(grep 'Maximum resident' $OUT/$n.rust.time | awk '{print $NF}') wall $(grep Elapsed $OUT/$n.rust.time | awk '{print $NF}')" >> $OUT/run.tsv
    done
    ;;
  verify)
    LIST=$1; DG=${2:-}
    if [ -n "$DG" ]; then
      # one Lean process per fixture with F1_DIGESTS set: its hashv calls are the F1REC digest lines on stderr
      mkdir -p $OUT/digests-lean $OUT/digests-rust; A2=$OUT/digests-rust
      : > $OUT/verify-lean.jsonl
      for f in $(cat $LIST); do
        n=$(basename $f); echo $f > $OUT/one.list
        F1_DIGESTS=1 /usr/bin/time -v -o $OUT/digests-lean/$n.time $LEAN verify $OUT/one.list $OUT/one.jsonl 2> $OUT/digests-lean/$n.err
        echo "lean $n exit $? peak_kb $(grep 'Maximum resident' $OUT/digests-lean/$n.time | awk '{print $NF}') wall $(grep Elapsed $OUT/digests-lean/$n.time | awk '{print $NF}')" >> $OUT/run.tsv
        cat $OUT/one.jsonl >> $OUT/verify-lean.jsonl
        grep '^F1REC	digest	' $OUT/digests-lean/$n.err | cut -f3- > $OUT/digests-lean/$n.digests
      done
    else
      A2=
      /usr/bin/time -v -o $OUT/verify-lean.time $LEAN verify $LIST $OUT/verify-lean.jsonl > $OUT/verify-lean.log 2>&1
      echo "lean verify exit $? peak_kb $(grep 'Maximum resident' $OUT/verify-lean.time | awk '{print $NF}') wall $(grep Elapsed $OUT/verify-lean.time | awk '{print $NF}')" >> $OUT/run.tsv
    fi
    /usr/bin/time -v -o $OUT/verify-rust.time $RUST verify $LIST $OUT/verify-rust.jsonl $A2 > $OUT/verify-rust.log 2>&1
    echo "rust verify exit $? peak_kb $(grep 'Maximum resident' $OUT/verify-rust.time | awk '{print $NF}') wall $(grep Elapsed $OUT/verify-rust.time | awk '{print $NF}')" >> $OUT/run.tsv
    ;;
esac
cat $OUT/run.tsv
