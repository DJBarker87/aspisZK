#!/usr/bin/env bash
# Build the demo page's WebAssembly prover from this repository and print its sha256.
# usage: bash build/page/build-page.sh            (run from anywhere inside a checkout)
#
# The wasm bytes depend on the absolute path of the sources: cargo's crate hashes for the path dependencies outside the
# page crate's own workspace include it, and --remap-path-prefix does not remove that. The build therefore always runs
# from one fixed path, PAGE_BUILD_DIR (default /var/tmp/aspis-page-build): the checkout is copied there first. Two clean
# builds at that path give the same bytes.
# Needs: rustup toolchain nightly-2026-09-17 with rust-src; wasm-bindgen-cli 0.2.130 (the version in Cargo.lock); the
# crates of demo-solflare-browser/Cargo.lock fetched once (cargo fetch --locked), since the build runs offline.
set -euo pipefail
src=$(git rev-parse --show-toplevel); commit=$(git -C "$src" rev-parse HEAD)
test -z "$(git -C "$src" status --porcelain)" || { echo "checkout has local changes" >&2; exit 2; }
W=${PAGE_BUILD_DIR:-/var/tmp/aspis-page-build}
rm -rf "$W"; mkdir -p "$W/src"
git -C "$src" archive "$commit" | tar -x -C "$W/src"
export CARGO_TARGET_DIR="$W/target" CARGO_NET_OFFLINE=true
export RUSTFLAGS="--cfg getrandom_backend=\"wasm_js\" -C panic=unwind -C target-feature=+exception-handling,+bulk-memory -C link-arg=-zstack-size=268435456 --remap-path-prefix=$W/src=/aspis --remap-path-prefix=$HOME=BUILD_HOME"
cd "$W/src/demo-solflare-browser"
cargo +nightly-2026-09-17 build --release --locked -Z build-std=std,panic_unwind --offline --target wasm32-unknown-unknown --lib
test "$(wasm-bindgen --version)" = "wasm-bindgen 0.2.130"
wasm-bindgen --target web --out-dir "$W/pkg" "$W/target/wasm32-unknown-unknown/release/demo_solflare_browser.wasm"
echo "commit $commit"
cd "$W/pkg" && sha256sum demo_solflare_browser_bg.wasm demo_solflare_browser.js
