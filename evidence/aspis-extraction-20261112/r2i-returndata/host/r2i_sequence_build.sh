#!/bin/bash
# Status: target not yet established
# Time expected in compilation of the instrumented sequence tool.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
S=$W/r2i/sequence-source
cp -a "$W/r2i/src-21257e92f27" "$S"
cp "$W/r2i/bin/r2i_pool_sequence.rs" "$S/tools/r1-cost-probe/src/bin/r2i_pool_sequence.rs.new"
mv "$S/tools/r1-cost-probe/src/bin/r2i_pool_sequence.rs.new" "$S/tools/r1-cost-probe/src/bin/r2i_pool_sequence.rs"
cp "$W/r2i/bin/r2i_pool_f3.rs" "$S/tools/r1-cost-probe/src/bin/r2i_pool_f3.rs.new"
mv "$S/tools/r1-cost-probe/src/bin/r2i_pool_f3.rs.new" "$S/tools/r1-cost-probe/src/bin/r2i_pool_f3.rs"
export CARGO_TARGET_DIR=$W/r2i/target/sequence-tool CARGO_BUILD_JOBS=4
cd "$S/tools/r1-cost-probe"
cargo +1.94.1 build --release --offline --locked --bin r2i_pool_sequence --bin r2i_pool_f3
cp "$CARGO_TARGET_DIR/release/r2i_pool_sequence" "$W/r2i/bin/r2i_pool_sequence.new"
mv "$W/r2i/bin/r2i_pool_sequence.new" "$W/r2i/bin/r2i_pool_sequence"
sha256sum "$W/r2i/bin/r2i_pool_sequence" "$W/r2i/bin/r2i_pool_sequence.rs"
cp "$CARGO_TARGET_DIR/release/r2i_pool_f3" "$W/r2i/bin/r2i_pool_f3.new"
mv "$W/r2i/bin/r2i_pool_f3.new" "$W/r2i/bin/r2i_pool_f3"
sha256sum "$W/r2i/bin/r2i_pool_f3" "$W/r2i/bin/r2i_pool_f3.rs"
