#!/bin/bash
# Lane R2F: X2c's handler-state recorder runs (fv_x2c_test.sh, recorder part, unchanged method): every test of
# pair_forest::tests in its own process with X2C_STATE_DUMP set, on one tree (deployed feature list, release,
# offline, locked, toolchain 1.94.1). Runs INSIDE one fv_slot.sh scope.
# Usage: r2f_state_dump.sh <tree dir> <target dir> <dump dir> [test-name regex, default ^pair_forest::tests::]
set -u
T=$1; TG=$2; D=$3; RX=${4:-^pair_forest::tests::}
mkdir -p $D
cd $T
E="env -i HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_TARGET_DIR=$TG"
FEAT=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
BIN=$(taskset --cpu-list 0-3 $E cargo +1.94.1 test --release --offline --locked -p aspis-pool --features $FEAT --lib --no-run --message-format=json 2>/dev/null | python3 -c 'import sys,json
for l in sys.stdin:
    try: m=json.loads(l)
    except Exception: continue
    if m.get("reason")=="compiler-artifact" and m.get("executable") and m["target"]["name"]=="aspis_pool" and m["profile"].get("test"): print(m["executable"])' | tail -1)
echo "bin $BIN $(sha256sum $BIN | cut -d' ' -f1)"
for t in $($BIN --list 2>/dev/null | sed -n 's/^\(.*\): test$/\1/p' | grep -E "$RX"); do
  X2C_STATE_DUMP=$D taskset --cpu-list 0-3 $BIN --exact $t --test-threads=1 > /dev/null 2>&1; echo "$t $?"
done > $D/exit-codes.txt
echo "recorded $(ls $D | wc -l) files"
