#!/usr/bin/env bash
# From an isolated build directory with a private copy of the PIN-5 host harness
# and lifecycle proof cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${SIM_SIGNER:?}" "${ELF:?}" "${CARGO_TARGET_DIR:?}" "${PROOF_CACHE:?}"
export PATH="$HOME/.cargo/bin:$PATH"
h=harness/stage/proofs/emission/r1-cost-probe
cap() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f 'exit=%x wall=%e rss=%M swaps=%W' "$@"
}
trace=harness/crates/aspis-statement/src/pool_v1/f5w24_trace.rs
echo "3c720aa222c6dbdb6a992c24ba80852d82451e540c8d2674d64687abd3d944f8  $trace" | sha256sum -c -
touch "$trace"
python3 "$here/witness_sol.py" lifecycle "$h/src/bin/funds10_lifecycle.rs"
python3 "$here/witness_sol.py" chain "$h/src/bin/funds10_chain.rs"
cap cargo +1.94.1 build --offline --locked --release -j3 --manifest-path "$h/Cargo.toml" \
  --features r1p-check,aspis-r1-cost-probe/aspis,aspis-r1-cost-probe/deterministic-test-seed \
  --bin funds10_lifecycle --bin funds10_chain > build-sol.log 2>&1
grep 'Compiling aspis-statement ' build-sol.log
rm -rf lifecycle-out chain-out
mkdir -p lifecycle-out chain-out
cap "$CARGO_TARGET_DIR/release/funds10_lifecycle" \
  "$ELF"/{aspis_pool,aspis_r1_cost_probe_program,spl_noop}.so \
  lifecycle-out/lifecycle.json "$PROOF_CACHE" > run-lifecycle.log 2>&1
cap "$CARGO_TARGET_DIR/release/funds10_chain" \
  "$ELF"/{aspis_pool,aspis_r1_cost_probe_program,spl_noop}.so \
  chain-out > run-chain.log 2>&1
