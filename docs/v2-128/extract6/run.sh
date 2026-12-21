#!/bin/bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
: "${SIM_SIGNER:?retained simulation signer required}"
export CARGO_TARGET_DIR="$PWD/target"
cap() {
  /usr/bin/time -f '%x %e %M %W' -o "$1.time" systemd-run --user --scope -q \
    -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "${@:2}"
}
sha256sum --check <<'EOF'
48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765  elf/aspis_pool.so
722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19  elf/aspis_r1_cost_probe_program.so
79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9  elf/spl_noop.so
EOF
python3 -B extract6/capture.py harness
cap build cargo +1.94.1 build --release --offline --locked -j3 \
  --manifest-path harness/stage/proofs/emission/r1-cost-probe/Cargo.toml \
  --features r1p-check,aspis-r1-cost-probe/aspis,aspis-r1-cost-probe/deterministic-test-seed,aspis-r1-cost-probe/program-build \
  --bin v2_pin5_chain_fixtures
cap record target/release/v2_pin5_chain_fixtures elf/aspis_pool.so \
  elf/aspis_r1_cost_probe_program.so elf/spl_noop.so captured
