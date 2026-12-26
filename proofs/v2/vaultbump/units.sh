#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cp -a src6 unit
python3 -B "$here/units.py" unit
export PATH=$HOME/.cargo/bin:$PATH
export CARGO_TARGET_DIR=$PWD/client/target
cd unit
run() {
    local name=$1
    shift
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f '%x %e %M %W' -o "../logs/$name.time" \
        cargo +1.94.1 test --release --locked --offline -j2 "$@" >"../logs/$name.log" 2>&1
}
mkdir -p crates/aspis-statement/tests
cat >crates/aspis-statement/tests/vaultbump.rs <<'RS'
extern crate alloc;
use aspis_statement::{decode_digest_canonical, encode_digest_canonical, poseidon2, pool_v1};
use aspis_statement::pool_v1::*;
#[path = "../src/pool_v1/pair_forest_accounts.rs"]
mod pair_forest_accounts;
RS
run codec -p aspis-statement --features pool-v1-kernel,r0,pool-v1-pair-forest-packed-range-audit,pool-v1-pair-forest-semantic-factor-audit --test vaultbump
pool=(--lib -p aspis-pool --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint,aspis-statement/r0,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit)
run authority "${pool[@]}" canonical_signing_bump
run registry "${pool[@]}" registry::
run init "${pool[@]}" -- vault_account_agrees require_initialized_empty_vault_copy_agrees
