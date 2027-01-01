#!/usr/bin/env bash
# Step 3c: host differential test, old PIN-9 permute24_pool (verbatim) vs full-swap permute24_pool,
# plus the five aspis_statement::poseidon24 hash primitives. Runs in a disposable copy of src9swap.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
rm -rf "$W/src9swap-test"; rsync -a "$W/src9swap/" "$W/src9swap-test/"
mkdir -p "$W/src9swap-test/programs/aspis-pool/tests"
cp "$W/diff_pool_poseidon.rs" "$W/src9swap-test/programs/aspis-pool/tests/"
cd "$W/src9swap-test"
features="v7-pair-forest-one-tx-candidate,r1-split-checkpoint,aspis-statement/r0,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit"
scope difftest env CARGO_TARGET_DIR=$W/tgt/difftest cargo test --release --offline --locked -j2 -p aspis-pool --test diff_pool_poseidon --features "$features"
grep -E "^test |test result" "$W/logs/difftest.log"
