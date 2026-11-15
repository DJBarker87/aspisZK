#!/bin/bash
# Status: target not yet established. Time in native tool compilation.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f2/r2i
cp "$D/bin/f2_decode_result.rs" "$D/src/tools/r1-cost-probe/src/bin/f2_decode_result.new"
mv "$D/src/tools/r1-cost-probe/src/bin/f2_decode_result.new" "$D/src/tools/r1-cost-probe/src/bin/f2_decode_result.rs"
cd "$D/src/tools/r1-cost-probe"
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
CARGO_TARGET_DIR=$D/target-tools CARGO_BUILD_JOBS=4 cargo +1.94.1 build --release --offline --locked --features trace --bin f2_decode_result
cp "$D/target-tools/release/f2_decode_result" "$D/bin-tools/f2_decode_result"
