#!/usr/bin/env bash
# Build and test the V2 client side from the main tree (browser wallet, services, CLI wallet, LiteSVM RPC stand-in).
#
#   build/programs/build-v2-client.sh WORK_DIR step...        (run from the repository root)
#   steps: lib-test service-test bins cli litesvm wasm
#
# Environment: WASM_TOOLS_BIN (wasm step) = directory holding wasm-bindgen 0.2.130; toolchains 1.94.1 and stable with the
# wasm32-unknown-unknown target installed.
# Every step runs in its own systemd scope (MemoryHigh 6G, MemoryMax 8G, MemorySwapMax 0, -j3), release profile,
# rustc 1.94.1, --locked --offline.  Paths are remapped (--remap-path-prefix) so that the binaries do not depend on
# the build directory.  Outputs: WORK_DIR/bins/{wallet_v2,relayer_v2,cosigner_v2,setup_v2,keeper_v2,cli_wallet_v2,
# cli_wallet_v2-crash,v2-litesvm-rpc}, WORK_DIR/pkg/* (WebAssembly module and JavaScript glue), logs in WORK_DIR/logs.
# No step writes into the source tree, so pin_check_main.sh and pin20/pin_check20.sh give the same result before and after a
# build.  The browser end-to-end scripts read the glue from v2-browser-wallet/web/pkg: copy WORK_DIR/pkg there in a scratch
# copy of the tree before running them.
set -uo pipefail
W=$(mkdir -p "${1:?work directory}" && cd "$1" && pwd); shift
ROOT=$(pwd)
export PATH=$HOME/.cargo/bin:${WASM_TOOLS_BIN:+$WASM_TOOLS_BIN:}$PATH   # WASM_TOOLS_BIN: directory with wasm-bindgen 0.2.130
export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_USER --remap-path-prefix=$ROOT=."
export CARGO_TARGET_DIR=$W/target PYTHONDONTWRITEBYTECODE=1
mkdir -p "$W/logs" "$W/bins"
scope() { local tag=$1; shift; systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time -f "%x %e %M %W" -o "$W/logs/$tag.time" "$@" >"$W/logs/$tag.log" 2>&1; local rc=$?; echo "$tag exit=$rc $(tail -n 1 "$W/logs/$tag.time")"; return $rc; }
for step in "$@"; do case $step in
  lib-test) scope lib-test cargo +1.94.1 test -p v2-browser-wallet --release --locked --offline -j3 --lib;;
  service-test) scope service-test cargo +1.94.1 test -p v2-wallet-service --release --locked --offline -j3;;
  bins) scope services cargo +1.94.1 build -p v2-wallet-service --release --locked --offline -j3 --bins
        scope wallet_v2 cargo +1.94.1 build -p v2-browser-wallet --release --locked --offline -j3 --bin wallet_v2
        for b in wallet_v2 relayer_v2 cosigner_v2 setup_v2 keeper_v2; do cp "$W/target/release/$b" "$W/bins/"; done;;
  cli) ( cd cli-wallet
         CARGO_TARGET_DIR=$W/target-cli scope cli cargo +1.94.1 build --release --locked --offline -j3
         cp "$W/target-cli/release/cli_wallet_v2" "$W/bins/cli_wallet_v2"
         CARGO_TARGET_DIR=$W/target-cli scope cli-crash cargo +1.94.1 build --release --locked --offline -j3 --features test-crash-hooks
         cp "$W/target-cli/release/cli_wallet_v2" "$W/bins/cli_wallet_v2-crash" );;
  litesvm) ( cd tools/litesvm-rpc
         CARGO_TARGET_DIR=$W/target-litesvm scope litesvm cargo +1.94.1 build --release --locked --offline -j3
         cp "$W/target-litesvm/release/v2-litesvm-rpc" "$W/bins/v2-litesvm-rpc" );;
  wasm) cp Cargo.lock "$W/logs/Cargo.lock.saved"
        export RUSTFLAGS="$RUSTFLAGS -C target-feature=+simd128,+bulk-memory"
        scope wasm cargo +stable build -p v2-browser-wallet --release --offline -j3 --target wasm32-unknown-unknown --lib --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
        scope bindgen wasm-bindgen --target web --no-typescript --out-dir "$W/pkg" "$W/target/wasm32-unknown-unknown/release/v2_browser_wallet.wasm"
        cmp Cargo.lock "$W/logs/Cargo.lock.saved" || cp "$W/logs/Cargo.lock.saved" Cargo.lock
        ( cd "$W/pkg" && sha256sum * );;
  *) echo "unknown step $step"; exit 2;;
esac; done
