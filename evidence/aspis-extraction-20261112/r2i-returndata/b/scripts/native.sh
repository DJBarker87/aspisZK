#!/bin/bash
# Status: target not yet established. Time expected in compilation and focused tests.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
export CARGO_TARGET_DIR=$W/r2ib/target/native-d634ff96a62 CARGO_BUILD_JOBS=4
cd "$W/r2ib/src-d634ff96a62"
unset ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID
cargo +1.94.1 test --release --offline --locked -p aspis-r1-cost-probe-program --features aspis --lib r2i_ -- --nocapture > "$W/r2ib/results/native-default-2.log" 2>&1
export ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q
for filter in r2i_real_proof_handlers_and_seeded_mutants r2ib_; do
 cargo +1.94.1 test --release --offline --locked -p aspis-r1-cost-probe-program --features aspis,no-entrypoint --lib "$filter" -- --nocapture > "$W/r2ib/results/native-2-$filter.log" 2>&1
done
cargo +1.94.1 test --release --offline --locked -p aspis-pool --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit --lib r2i_ -- --nocapture > "$W/r2ib/results/native-pool.log" 2>&1
rm -rf "$CARGO_TARGET_DIR"
