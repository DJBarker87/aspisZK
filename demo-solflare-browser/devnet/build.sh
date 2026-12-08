#!/usr/bin/env bash
# Expected work: native optimized compile of the relayer service and setup_sol tool, plus page wasm.
set -euo pipefail
O="$HOME/project-offloads"; W="$O/demo-sol-20261203"
export PATH="$HOME/.cargo/bin:$O/wasm-probe-20261123/tools/bin:$PATH"
export CARGO_BUILD_JOBS=4 CARGO_NET_OFFLINE=true
cd "$W/src"
CARGO_TARGET_DIR="$W/native-target" cargo +1.94.1 build --release --offline --manifest-path crates/aspis-wallet/Cargo.toml --features release-quick --bin relayer --bin setup_sol
cd "$W/src/demo-solflare-browser"
export RUSTFLAGS="--cfg getrandom_backend=\"wasm_js\" -C panic=unwind -C target-feature=+exception-handling,+bulk-memory -C link-arg=-zstack-size=268435456 --remap-path-prefix=$HOME=BUILD_HOME"
CARGO_TARGET_DIR="$W/wasm-target" cargo +nightly-2026-09-17 build --release -Z build-std=std,panic_unwind --offline --target wasm32-unknown-unknown --lib
rm -rf web/pkg
wasm-bindgen --target web --out-dir web/pkg "$W/wasm-target/wasm32-unknown-unknown/release/demo_solflare_browser.wasm"
sha256sum "$W/native-target/release/relayer" "$W/native-target/release/setup_sol" "$W/src/demo-solflare-browser/web/pkg/demo_solflare_browser_bg.wasm"
