#!/usr/bin/env bash
# Run on BUILD_HOST with two separate clean copies of the R2 source,
# one for the production builds and one for parity. Use a fresh output directory.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
prod=$(realpath "${1:?R2 production tree}")
bench=$(realpath "${2:?R2 test tree}")
mkdir "${3:?new output directory}"
out=$(realpath "$3")
elf=$(realpath "${ELF:?}")
aux=$(realpath "${AUX:?}")
chrome=$(realpath "${CHROME:?}")
export LITESVM_RPC_BIN=$(realpath "${LITESVM_RPC_BIN:?}")
export CARGO_TARGET_DIR="$out/target"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
mkdir "$out/bins"
cp "$LITESVM_RPC_BIN" "$out/bins/v2-litesvm-rpc"
cp "$prod/v2-browser-wallet/demo_server_v2.py" "$out/single_server.py"
scope() {
  local name=$1
  shift
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "$out/$name.time" -f '%x %e %M %W' "$@"
}
for mode in client bench; do
  args=()
  if [[ $mode == bench ]]; then cd "$bench"; args+=(--bench); else cd "$prod"; fi
  export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_USER --remap-path-prefix=$PWD=."
  # Services depend on the unified workspace. Build them before the client overlay.
  if [[ $mode == client ]]; then
    scope service cargo +1.94.1 build --offline --locked --release -j3 -p v2-wallet-service --bins
    cp "$CARGO_TARGET_DIR"/release/{cosigner_v2,relayer_v2,keeper_v2,setup_v2} "$out/bins/"
  fi
  python3 "$here/overlay.py" . "${args[@]}"
  sha256sum --quiet -c "$here/$mode.sha256"
  scope "$mode-cli" cargo +1.94.1 build --release --locked --offline -j3 -p v2-browser-wallet --bin wallet_v2
  cp "$CARGO_TARGET_DIR/release/wallet_v2" "$out/$mode-cli"
  (
    cp Cargo.lock "$out/$mode.lock"
    trap 'cp "$out/$mode.lock" Cargo.lock' EXIT
    export RUSTFLAGS="$RUSTFLAGS -C target-feature=+simd128,+bulk-memory"
    scope "$mode-wasm" cargo +stable build --offline --release -j3 -p v2-browser-wallet \
      --target wasm32-unknown-unknown --lib \
      --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
    scope "$mode-bind" wasm-bindgen --target web --no-typescript --out-dir v2-browser-wallet/web/pkg \
      "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/v2_browser_wallet.wasm"
  )
done
cd "$prod"
cp "$out/client-cli" "$out/bins/wallet_v2"
for pkg in v2-browser-wallet v2-wallet-service; do
  scope "$pkg" cargo +1.94.1 test --release --locked --offline -j3 -p "$pkg"
done
scope node node --test v2-browser-wallet/test/*.test.mjs "$here/nonces.test.mjs"
w="$prod/v2-browser-wallet"
common=("$elf" "$aux" "$aux/spl_noop.so" "$out/bins")
scope cli python3 "$w/test_cli_wallet_v2.py" "$out/cli" "${common[@]}" "$out/cli.json"
# The original R2 HTTP server has no cross-origin isolation headers.
# Explicitly force and check the single-thread fallback on reproduction.
sed -e 's/threads=8/no_sab=1/g' -e "s/==8 and res\['prover_mode'\]=='sab-mt'/==1 and res['prover_mode']=='single-fallback'/g" \
  "$w/v2_wallet_e2e.py" > "$out/single.py"
grep -q single-fallback "$out/single.py"
scope single python3 "$out/single.py" "$out/single" "${common[@]}" \
  "$w/web" "$out/single_server.py" "$out/single.json"
scope parallel python3 "$w/v2_wallet_e2e.py" "$out/parallel" "${common[@]}" \
  "$w/web" "$w/demo_server_v2.py" "$out/parallel.json"
scope parity python3 "$here/parity.py" "$bench/v2-browser-wallet/web" "$out/bench-cli" \
  "$chrome" "$out/profile" >"$out/parity.json"
