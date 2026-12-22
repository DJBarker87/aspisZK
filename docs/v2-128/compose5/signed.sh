#!/usr/bin/env bash
# Start in a fresh sibling with private harness, target and runtime copies.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export CARGO_TARGET_DIR="$PWD/target"
: "${ELF:?}" "${SIM_SIGNER:?}"
for path in observing observed withdrawal-run; do test ! -e "$path"; done
cap() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f 'exit=%x wall=%e rss=%M swaps=%W' "$@"
}
(cd harness && sha256sum --quiet -c "$here/../funds9/harness.sha256")
echo "7303c29ff2018408c23a2e4d526e798f13b4d5bd049139d4644f6f413c5b731e  runtime/src/invoke_context.rs" | sha256sum -c -
python3 -B "$here/observe.py"
if [[ ${1:-} == --pin5-digests ]]; then
  python3 -B "$here/../compose6/signed.py"
fi
touch harness/crates/aspis-statement/src/pool_v1/f5w24_trace.rs
cap cargo +1.94.1 build --locked --offline --release -j3 \
  --manifest-path harness/stage/proofs/emission/r1-cost-probe/Cargo.toml \
  --features r1p-check,aspis-r1-cost-probe/aspis,aspis-r1-cost-probe/deterministic-test-seed \
  --bin compose5 >build.log 2>&1
cap target/release/compose5 "$ELF"/{aspis_pool,aspis_r1_cost_probe_program,spl_noop}.so \
  withdrawal-run >run.log 2>&1
python3 -B "$here/../funds9/receipt.py" withdrawal-run "$ELF" run.log > withdrawal.json
python3 -B "$here/collect.py"
