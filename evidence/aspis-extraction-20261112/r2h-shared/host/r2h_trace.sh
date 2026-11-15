#!/bin/bash
# Lane R2H (runs INSIDE fv_slot.sh, FV_CAP_G=4): per-function compute of round 2h part 2. The method of the lead's
# W/fv_opt_prof.sh: the round tree's own one_tx_worst built with LiteSVM register tracing (the litesvm line of
# tools/r1-cost-probe/Cargo.toml given the feature register-tracing, in a COPY of the tree, W/r2h/src-trace; the gated
# tree is not touched), then one traced run of the heaviest scenario (withdrawal at page rollover, N = 255, seed 60) per
# verifier ELF: the head's (33d66a28, attempt R2H-c1-meas) and the round's (02ce4424, attempt R2H-c2-meas), each with the
# head's Pool ELF (6302e355, R2H-c2-pool), each into its own trace directory. Attribution: r2h_trace_count.py.
# Time is expected in compilation (one cold native build of the tool), then two fixture proofs and two traced runs.
set -u
W=/home/dombarker/project-offloads/future-version-20261111; R=$W/r2h
ENVV="HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4"
test ! -e $R/src-trace || { echo "exists: $R/src-trace"; exit 2; }
cp -a $R/src-f0b57a47776 $R/src-trace
sed -i 's/^litesvm = "=0.16.0"$/litesvm = { version = "=0.16.0", features = ["register-tracing"] }/' $R/src-trace/tools/r1-cost-probe/Cargo.toml
grep -n '^litesvm' $R/src-trace/tools/r1-cost-probe/Cargo.toml
( cd $R/src-trace/tools/r1-cost-probe && taskset --cpu-list 0-3 env -i $ENVV CARGO_TARGET_DIR=$R/target/native-trace cargo +1.94.1 build --release --offline --features trace --bin one_tx_worst ) > $R/trace-build.log 2>&1; echo "tool build exit $?"
B=$R/target/native-trace/release/one_tx_worst; sha256sum $B
H=$R/out/R2H-c1-meas/artifacts/aspis_r1_cost_probe_program.so; N=$R/out/R2H-c2-meas/artifacts/aspis_r1_cost_probe_program.so; P=$R/out/R2H-c2-pool/artifacts/aspis_pool.so
sha256sum $H $N $P
for L in head:$H round:$N; do
  T=${L%%:*}; E=${L#*:}; TD=$R/traces/$T; test ! -e $TD || { echo "exists: $TD"; exit 2; }; mkdir -p $TD
  ( SBF_TRACE_DIR=$TD ASPIS_SOURCE_REVISION=$(cat $R/src-f0b57a47776/FROZEN_COMMIT) taskset --cpu-list 0-3 $B $W/devnet/PIN2_TRANSACTIONS.json $P $R/traces/worst-$T.json withdrawal:255:60:basic X=$E ) > $R/traces/run-$T.log 2>&1; echo "traced run $T exit $?"
  for f in $TD/*.program_id; do echo "$T $(basename $f .program_id) $(cat $f) $(stat -c %s ${f%.program_id}.regs)"; done
done
python3 -I $R/bin/r2h_trace_count.py /home/dombarker/.cache/solana/v1.54/platform-tools/llvm/bin/llvm-objdump $H $R/traces/head $N $R/traces/round 0xd7ee8
du -sh $R/traces $R/target/native-trace
