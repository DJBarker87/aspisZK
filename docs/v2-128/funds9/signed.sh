#!/usr/bin/env bash
# From an isolated build directory with a private copy of the PIN-5 host harness.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${SIM_SIGNER:?}" "${ELF:?}" "${CARGO_TARGET_DIR:?}"
h=harness/stage/proofs/emission/r1-cost-probe
test ! -e withdrawal-run
cap() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f 'exit=%x wall=%e rss=%M swaps=%W' "$@"
}
(cd harness && sha256sum -c "$here/harness.sha256")
trace=harness/crates/aspis-statement/src/pool_v1/f5w24_trace.rs
echo "3c720aa222c6dbdb6a992c24ba80852d82451e540c8d2674d64687abd3d944f8  $trace" | sha256sum -c -
# A copied target can have a newer timestamp than the corrected trace builder.
touch "$trace"
python3 "$here/witness.py" "$h/src/bin/funds9.rs"
cap cargo +1.94.1 build --offline --locked --release -j3 --manifest-path "$h/Cargo.toml" \
  --features r1p-check,aspis-r1-cost-probe/aspis,aspis-r1-cost-probe/deterministic-test-seed \
  --bin funds9 > build.log 2>&1
grep 'Compiling aspis-statement ' build.log
cap "$CARGO_TARGET_DIR/release/funds9" "$ELF"/{aspis_pool,aspis_r1_cost_probe_program,spl_noop}.so \
  withdrawal-run > run.log 2>&1
python3 "$here/receipt.py" withdrawal-run "$ELF" run.log > withdrawal.json
python3 - withdrawal.json "$here/withdrawal.json" <<'PY'
import json, sys
def stable(path):
    with open(path) as f:
        data = json.load(f)
    data['signed_run'].pop()  # time and peak memory vary
    return data
if stable(sys.argv[1]) != stable(sys.argv[2]):
    sys.exit('Signed withdrawal differs from the committed observation')
PY
