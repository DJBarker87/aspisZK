#!/usr/bin/env bash
# From the work directory, with V2 pointing to docs/v2-128.
set -euo pipefail
: "${V2:?}" "${ASPIS_TOOLS_BIN:?}" "${LEAN_BIN_DIR:?}"
source "$V2/xclient/common.sh"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="$PWD/target"
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'
(cd "$ASPIS_TOOLS_BIN"; sha256sum charon charon-driver aeneas) | diff - "$V2/extract/tools.sha256"
pkg=$1
ns=$2
out=$PWD/$pkg
mkdir -p "$out"
scope versions bash -ec '"$1/charon" version; "$1/aeneas" -version; rustc --version; cargo --version; "$2/lean" --version' _ "$ASPIS_TOOLS_BIN" "$LEAN_BIN_DIR"
diff -u "$V2/pin5/versions.txt" "$out/versions.log"
cd "rust/$pkg"
scope charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
  --include core::option::Option --include core::result::Result --include core::option::_::ok_or \
  --start-from crate --dest-file "$out/out.llbc" -- --manifest-path "$PWD/Cargo.toml" \
  --locked --offline --release --lib --jobs 2
cd "$out"
scope aeneas "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
    -max-recdepth 4096 -backend lean -namespace "$ns" -dest "$out/raw" -subdir "$ns" -split-files "$out/out.llbc"
sha256sum raw/"$ns"/*.lean
