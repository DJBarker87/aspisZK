#!/bin/bash
# NX9 trace check (zk-73, 15 Nov 2026): aspis-next cfcb11d3f2a (trace confined to the binaries that read it).
# 1. both programs byte-identical to a2e8a2a9e20 (33d66a28 / 6302e355);
# 2. devnet_spend built as the client (--features r1p-check) has no trace::VALUES symbol; control: same build at a2e8a2a9e20 (src-nx8) has it;
# 3. one_tx_worst builds with --features trace and is refused without it;
# 4. the cost-probe crate checks with --features trace alone.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
cd $W
ENVV="HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4"
echo "== 1 ELFs"
bash fv_frz_build.sh nx9-meas src-nx9 aspis 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > nx9-meas.log 2>&1; echo "meas-exit $?"
bash fv_pool_build.sh PL-nx9 src-nx9 > nx9-pool.log 2>&1; echo "pool-exit $?"
V=$(sha256sum out/nx9-meas/artifacts/aspis_r1_cost_probe_program.so | cut -d" " -f1)
P=$(sha256sum out/PL-nx9/artifacts/aspis_pool.so | cut -d" " -f1)
echo "nx9 verifier $V pool $P"
[ "$V" = 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea ] && [ "$P" = 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a ] && echo "ELF identity with a2e8a2a9e20: YES" || echo "ELF identity with a2e8a2a9e20: NO"
for S in src-nx9 src-nx8; do
  echo "== 2 devnet_spend client build, $S"
  ( cd $W/$S/tools/r1-cost-probe && env -i $ENVV CARGO_TARGET_DIR=$W/target/trace-check-$S cargo +1.94.1 build --release --offline --locked --features r1p-check --bin devnet_spend > $W/nx9-ds-$S.log 2>&1 ); echo "build-exit $?"
  B=$W/target/trace-check-$S/release/devnet_spend
  echo "trace VALUES symbols: $(nm -C $B 2>/dev/null | grep -c 'trace::VALUES')"
  echo "trace take symbols: $(nm -C $B 2>/dev/null | grep -c 'trace::take')"
done
echo "== 3 one_tx_worst"
( cd $W/src-nx9/tools/r1-cost-probe && env -i $ENVV CARGO_TARGET_DIR=$W/target/trace-check-src-nx9 cargo +1.94.1 build --release --offline --locked --bin one_tx_worst > $W/nx9-worst-nofeat.log 2>&1 ); echo "without trace: exit $? ($(grep -c 'requires the features' $W/nx9-worst-nofeat.log) 'requires the features' lines)"
( cd $W/src-nx9/tools/r1-cost-probe && env -i $ENVV CARGO_TARGET_DIR=$W/target/trace-check-src-nx9 cargo +1.94.1 build --release --offline --locked --features trace --bin one_tx_worst > $W/nx9-worst.log 2>&1 ); echo "with trace: exit $?"
echo "== 4 crate with trace alone"
( cd $W/src-nx9 && env -i $ENVV CARGO_TARGET_DIR=$W/target/trace-check-src-nx9 cargo +1.94.1 check --offline --locked -p aspis-r1-cost-probe --no-default-features --features trace > $W/nx9-crate-trace.log 2>&1 ); echo "check exit $?"
echo NX9-DONE
