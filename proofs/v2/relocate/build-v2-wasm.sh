#!/usr/bin/env bash
# Canonical reproducible WebAssembly build recipe for Aspis V2 (`v2-browser-wallet`),
# shared by the JavaScript SDK (`packages/aspis-pay`) and the public demo bundles
# (`proofs/v2/publicdemo`).
#
# Pins toolchain (+1.94.1), codegen units (1), locale/timezone, path remapping
# (`$HOME -> BUILD_USER`, build source root -> `.`), SIMD/bulk-memory flags, and
# wasm-bindgen 0.2.130 inside a capped systemd user scope (`MemoryHigh=6G`,
# `MemoryMax=8G`, `MemorySwapMax=0`, `-j3`). Never modifies SRC_DIR.
#
# Usage:
#   build/programs/build-v2-wasm.sh --src REPO_SRC --work WORK_DIR --out OUT_DIR \
#       [--variant devnet|edgenet] [--wasm-bindgen PATH] [--verify-reproducible]
set -euo pipefail
export LC_ALL=C
export TZ=UTC
export SOURCE_DATE_EPOCH=0
export PYTHONDONTWRITEBYTECODE=1

SRC_DIR=""
WORK_DIR=""
OUT_DIR=""
VARIANT="devnet"
WASM_BINDGEN="${WASM_BINDGEN:-wasm-bindgen}"
VERIFY_REPRO=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --src) SRC_DIR=$(realpath "$2"); shift 2 ;;
    --work) WORK_DIR="$2"; shift 2 ;;
    --out) OUT_DIR="$2"; shift 2 ;;
    --variant) VARIANT="$2"; shift 2 ;;
    --wasm-bindgen) WASM_BINDGEN="$2"; shift 2 ;;
    --verify-reproducible) VERIFY_REPRO=1; shift ;;
    -h|--help) sed -n '2,15p' "$0"; exit 0 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

[[ -n "$SRC_DIR" && -n "$WORK_DIR" && -n "$OUT_DIR" ]] || {
  echo "usage: $0 --src REPO_SRC --work WORK_DIR --out OUT_DIR [--variant devnet|edgenet] [--wasm-bindgen PATH] [--verify-reproducible]" >&2
  exit 2
}
[[ "$VARIANT" == "devnet" || "$VARIANT" == "edgenet" ]] || {
  echo "invalid --variant $VARIANT (expected devnet or edgenet)" >&2
  exit 2
}

mkdir -p "$WORK_DIR/logs" "$OUT_DIR"
WORK_DIR=$(realpath "$WORK_DIR")
OUT_DIR=$(realpath "$OUT_DIR")
export PATH="$HOME/.cargo/bin:$(dirname "$WASM_BINDGEN"):$PATH"

RUST_TOOLCHAIN="${RUST_TOOLCHAIN:-stable}"
RUSTC_VER=$(rustc +"$RUST_TOOLCHAIN" --version 2>&1 || true)
if [[ "$RUSTC_VER" != *"1.94.1"* ]]; then
  echo "expected rustc 1.94.1 on +$RUST_TOOLCHAIN, got: $RUSTC_VER" >&2
  exit 2
fi
WB_VER=$("$WASM_BINDGEN" --version 2>&1 || true)
if [[ "$WB_VER" != *"0.2.130"* ]]; then
  echo "expected wasm-bindgen 0.2.130, got: $WB_VER" >&2
  exit 2
fi

build_once() {
  local tag=$1
  local src_copy=$2
  local target_dir=$3
  local pkg_out=$4
  local log_dir="$WORK_DIR/logs"

  rm -rf "$src_copy" "$target_dir" "$pkg_out"
  mkdir -p "$src_copy" "$pkg_out"
  (cd "$SRC_DIR" && tar -cf - --exclude='./target' --exclude='./.git' --exclude='./cli-wallet/target' --exclude='./crates/aspis-pay/target' --exclude='./packages/aspis-pay/node_modules' .) \
    | (cd "$src_copy" && tar -xf -)

  if [[ "$VARIANT" == "edgenet" ]]; then
    python3 -B "$src_copy/proofs/v2/edgenet3/edgenet_wallet_overlay.py" "$src_copy" BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1 >"$log_dir/$tag-overlays.log" 2>&1
    python3 -B "$src_copy/proofs/v2/edgenetpq/edgenet_browser_pq_overlay.py" "$src_copy" >>"$log_dir/$tag-overlays.log" 2>&1
    python3 -B "$src_copy/proofs/v2/r17/edgenet_browser_r17_overlay.py" "$src_copy" >>"$log_dir/$tag-overlays.log" 2>&1
  fi

  (
    cd "$src_copy"
    export CARGO_TARGET_DIR="$target_dir"
    export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
    export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_USER --remap-path-prefix=$src_copy=. -C target-feature=+simd128,+bulk-memory"
    local offline_flag="--offline"
    if [[ "$VARIANT" == "edgenet" ]]; then
      # Edgenet overlay adds fips204/blake3 crates; still uses local cargo cache when warm.
      offline_flag="--offline"
    fi
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$log_dir/$tag-cargo.time" \
      cargo +"$RUST_TOOLCHAIN" build -p v2-browser-wallet --release $offline_flag -j3 \
        --target wasm32-unknown-unknown --lib \
        --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"' \
      >"$log_dir/$tag-cargo.log" 2>&1
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$log_dir/$tag-bindgen.time" \
      "$WASM_BINDGEN" --target web --no-typescript --out-dir "$pkg_out" \
        "$target_dir/wasm32-unknown-unknown/release/v2_browser_wallet.wasm" \
      >"$log_dir/$tag-bindgen.log" 2>&1
  )

  local wasm="$pkg_out/v2_browser_wallet_bg.wasm"
  local js="$pkg_out/v2_browser_wallet.js"
  local wsha jsha sri bytes
  wsha=$(sha256sum "$wasm" | awk '{print $1}')
  jsha=$(sha256sum "$js" | awk '{print $1}')
  sri="sha256-$(openssl dgst -sha256 -binary "$wasm" | base64 -w0)"
  bytes=$(stat -c %s "$wasm")
  echo "$tag variant=$VARIANT bytes=$bytes wasm_sha256=$wsha js_sha256=$jsha sri=$sri cargo=($(cat "$log_dir/$tag-cargo.time")) bindgen=($(cat "$log_dir/$tag-bindgen.time"))"
}

if [[ "$VERIFY_REPRO" -eq 1 ]]; then
  build_once "repro_${VARIANT}_1" "$WORK_DIR/src-${VARIANT}-a" "$WORK_DIR/target-${VARIANT}-a" "$WORK_DIR/pkg-${VARIANT}-a"
  build_once "repro_${VARIANT}_2" "$WORK_DIR/src-${VARIANT}-b" "$WORK_DIR/target-${VARIANT}-b" "$WORK_DIR/pkg-${VARIANT}-b"
  cmp -s "$WORK_DIR/pkg-${VARIANT}-a/v2_browser_wallet_bg.wasm" "$WORK_DIR/pkg-${VARIANT}-b/v2_browser_wallet_bg.wasm" \
    || { echo "FAIL: $VARIANT clean builds produced different .wasm bytes" >&2; exit 1; }
  cmp -s "$WORK_DIR/pkg-${VARIANT}-a/v2_browser_wallet.js" "$WORK_DIR/pkg-${VARIANT}-b/v2_browser_wallet.js" \
    || { echo "FAIL: $VARIANT clean builds produced different .js bytes" >&2; exit 1; }
  echo "PASS: two clean $VARIANT builds produced byte-identical .wasm and .js"
  rm -rf "$OUT_DIR" && mkdir -p "$OUT_DIR"
  cp -a "$WORK_DIR/pkg-${VARIANT}-a/." "$OUT_DIR/"
  rm -rf "$WORK_DIR/src-${VARIANT}-a" "$WORK_DIR/src-${VARIANT}-b" "$WORK_DIR/target-${VARIANT}-a" "$WORK_DIR/target-${VARIANT}-b"
else
  build_once "wasm_${VARIANT}" "$WORK_DIR/src-${VARIANT}" "$WORK_DIR/target-${VARIANT}" "$OUT_DIR"
  rm -rf "$WORK_DIR/src-${VARIANT}" "$WORK_DIR/target-${VARIANT}"
fi
