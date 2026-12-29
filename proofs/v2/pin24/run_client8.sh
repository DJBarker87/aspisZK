#!/usr/bin/env bash
# Build and test V2-PIN-8 (Client R16) wallets (native CLI + service + production WASM +
# 1T/8T headless Chrome 8-case matrix + LiteSVM replay) in capped 6/8 GiB scopes on BUILD_HOST.
#
# Required env vars:
#   WASM_BINDGEN  path to wasm-bindgen 0.2.130
#   CHROME        path to headless Chrome binary
#   LITESVM_BIN   path to v2-litesvm-rpc binary
# Optional env vars:
#   CACHE_NATIVE  path to warm native Cargo target dir to copy
#   CACHE_WASM    path to warm wasm Cargo target dir to copy
set -euo pipefail

W=$(realpath "${1:?pin8.work directory}")
V=$(realpath "${2:?docs/v2-128 directory}")
: "${WASM_BINDGEN:?}" "${CHROME:?}" "${LITESVM_BIN:?}"

export PATH="$HOME/.cargo/bin:/usr/bin:/bin"
export RAYON_NUM_THREADS=2
export PYTHONDONTWRITEBYTECODE=1

mkdir -p "$W/logs" "$W/evidence" "$W/pkg-prod" "$W/pkg-bench"

scope() {
  local tag=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f '%x\t%e\t%M\t%W' -o "$W/logs/$tag.time" "$@" \
    >"$W/logs/$tag.log" 2>&1 || { local rc=$?; echo "FAILED $tag (rc=$rc):"; tail -35 "$W/logs/$tag.log"; return "$rc"; }
  echo "$tag: $(cat "$W/logs/$tag.time")"
}

# Warm Cargo target caches (copies, never mutates source cache)
if [[ -n ${CACHE_NATIVE:-} && ! -d "$W/client8-target-native" ]]; then
  cp -a "$CACHE_NATIVE" "$W/client8-target-native"
fi
if [[ -n ${CACHE_WASM:-} && ! -d "$W/client8-target-wasm" ]]; then
  cp -a "$CACHE_WASM" "$W/client8-target-wasm"
fi

C="$W/client8"
export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$C=/aspis-v2"

# 1-3. Rust unit tests + native service/CLI binaries (skippable via SKIP_NATIVE=1 when already built)
if [[ ${SKIP_NATIVE:-0} != 1 ]]; then
(
  cd "$C"
  export CARGO_TARGET_DIR="$W/client8-target-native"
  scope wallet_unit cargo +stable test -p v2-browser-wallet --lib --release --offline -j2 \
    --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
  # 2. Relayer unit tests (R14 parallel staging + R15 fastpay intact)
  scope relayer_unit cargo +stable test -p v2-wallet-service --bin relayer_v2 --release --offline -j2 \
    --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
  # 3. Build service binaries (relayer_v2, keeper_v2, setup_v2, cosigner_v2) + CLI wallet (cli_wallet_v2)
  scope build_service cargo +stable build -p v2-wallet-service --bins --release --offline -j2 \
    --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
  scope build_cli cargo +stable build --manifest-path docs/v2-128/cli-wallet/Cargo.toml --release --offline -j2 \
    --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
)
fi

# 4. Live signed LiteSVM end-to-end test: PIN-8 CLI wallet + FVK/IVK + watch-only nullifier spend detection +
#    address issuing + phrase/Solflare+password restore + R14/R15 relayer fastpay
if [[ ${SKIP_PROD_WASM:-0} != 1 ]]; then
rm -rf "$W/wallet16-gate"
scope wallet16_litesvm python3 -B "$V/pin24/test_pin8_wallet_litesvm.py" \
  "$W/wallet16-gate" "$W/elf" "$W/client8-target-native/release" \
  "$W/client8-target-native/release/relayer_v2" \
  "$W/client8-target-native/release/cli_wallet_v2" \
  "$LITESVM_BIN" "$W/evidence/wallet16-litesvm.json"

# 5. Build CLEAN production WASM (+simd128,+bulk-memory, remapped paths, no bench-split)
(
  cd "$C"
  export CARGO_TARGET_DIR="$W/client8-target-wasm"
  export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$C=/aspis-v2 -C target-feature=+simd128,+bulk-memory"
  scope build_wasm_prod cargo +stable build -p v2-browser-wallet --release --offline -j2 \
    --target wasm32-unknown-unknown --lib \
    --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
  scope bindgen_prod "$WASM_BINDGEN" --target web --no-typescript --out-dir "$W/pkg-prod" \
    "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/v2_browser_wallet.wasm"
)
# Verify 0 host-path / username leaks in production WASM and record SHA-256 + SRI
WASM_PROD="$W/pkg-prod/v2_browser_wallet_bg.wasm"
LEAKS=$(strings "$WASM_PROD" | grep -cE "/home/|$(whoami)|100\.108\." || true)
echo "wasm_prod_leaks=$LEAKS"
test "$LEAKS" -eq 0
WASM_SHA=$(sha256sum "$WASM_PROD" | awk '{print $1}')
WASM_BYTES=$(stat -c %s "$WASM_PROD")
WASM_SRI="sha256-$(openssl dgst -sha256 -binary "$WASM_PROD" | openssl base64 -A)"
printf "v2_browser_wallet_bg.wasm\t%s\t%s\t%s\n" "$WASM_BYTES" "$WASM_SHA" "$WASM_SRI" > "$W/evidence/wasm-prod.tsv"
cat "$W/evidence/wasm-prod.tsv"
fi

# 6. Node.js production WASM key-tree / FVK / IVK / v4 address / seed restoration verification
scope wasm_node node "$V/pin24/test_wasm_node.mjs" "$W/pkg-prod"
cat "$W/logs/wasm_node.log"

# 7. Build benchmark WASM (--features bench-split) for headless Chrome 8T & 1T 8-case matrix
(
  cd "$C"
  export CARGO_TARGET_DIR="$W/client8-target-wasm"
  export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_HOME --remap-path-prefix=$C=/aspis-v2 -C target-feature=+simd128,+bulk-memory"
  scope build_wasm_bench cargo +stable build -p v2-browser-wallet --release --offline -j2 \
    --target wasm32-unknown-unknown --lib --features bench-split \
    --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
  scope bindgen_bench "$WASM_BINDGEN" --target web --no-typescript --out-dir "$W/pkg-bench" \
    "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/v2_browser_wallet.wasm"
)

# 8. Headless Chrome 8-thread and 1-thread proving benchmarks + LiteSVM signed 8-case matrix replay
rm -rf "$W/browser-cache-8t" "$W/browser-cache-1t"
scope chrome_8t python3 -B "$V/pin24/chrome_bench.py" "$CHROME" "$W/cache-241-2" "$W/pkg-bench" "$C/v2-browser-wallet/web" "$W/browser-cache-8t" 8
cp "$W/logs/chrome_8t.log" "$W/evidence/browser-8t.jsonl"

scope chrome_1t python3 -B "$V/pin24/chrome_bench.py" "$CHROME" "$W/cache-241-2" "$W/pkg-bench" "$C/v2-browser-wallet/web" "$W/browser-cache-1t" 1
cp "$W/logs/chrome_1t.log" "$W/evidence/browser-1t.jsonl"

export SIM_SIGNER="$W/../sim-keys/oct24"
scope replay_browser_8t env BUMP=241 REG=2 \
  "$W/harness-target/release/v2_pin6_lifecycle_matrix" \
  "$W/elf/aspis_pool.so" "$W/elf/aspis_r1_cost_probe_program.so" "$W/elf/spl_noop.so" \
  "$W/evidence/browser-matrix-8t.json" "$W/browser-cache-8t"

scope replay_browser_1t env BUMP=241 REG=2 \
  "$W/harness-target/release/v2_pin6_lifecycle_matrix" \
  "$W/elf/aspis_pool.so" "$W/elf/aspis_r1_cost_probe_program.so" "$W/elf/spl_noop.so" \
  "$W/evidence/browser-matrix-1t.json" "$W/browser-cache-1t"

echo "=== ALL CLIENT R16 + WASM + BROWSER 8T/1T MATRIX GATES PASSED ==="
