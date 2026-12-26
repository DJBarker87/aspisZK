#!/usr/bin/env bash
# Args: clean source export, unused output directory, private Charon cache.
source "$(dirname "$0")/../xclient/common.sh"
tree=$(realpath "${1:?source}")
mkdir "${2:?output}"
out=$(realpath "$2")
CARGO_TARGET_DIR=$(realpath -m "${3:?cache}")
export CARGO_TARGET_DIR
: "${ASPIS_TOOLS_BIN:?}" "${LEAN_BIN_DIR:?}"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'
(cd "$ASPIS_TOOLS_BIN"; sha256sum charon charon-driver aeneas) | diff - "$v2/extract/tools.sha256"
scope versions bash -ec '"$1/charon" version; "$1/aeneas" -version; rustc --version; cargo --version; "$2/lean" --version' \
    _ "$ASPIS_TOOLS_BIN" "$LEAN_BIN_DIR"
diff -u "$v2/pin5/versions.txt" "$out/versions.log"
mkdir "$out/source"
cp -R "$tree/." "$out/source/"
cd "$out/source"
sha256sum --quiet -c "$here/candidate.sha256"
python3 -B "$v2/clientproof4/root.py" .
roots=(--start-from crate::f5w24_prover::client_worker_root)
scope charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
    --include core::option::Option --include core::result::Result --include core::option::_::ok_or \
    --include aspis_r1_cost_probe --include aspis_statement --include aspis_core --include aspis_prover \
    --opaque aspis_prover::host_hashv --opaque aspis_prover::state_only_hiding::volatile_store \
    --opaque crate::speed_kernels::sha256_fast::sha256 "${roots[@]}" --dest-file "$out/out.llbc" \
    -- --manifest-path "$PWD/crates/aspis-r1-cost-probe/Cargo.toml" --locked --offline --release \
    --lib --jobs 3 --features r1p-check,aspis
cd "$out"
scope aeneas "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
    -max-recdepth 4096 -backend lean -namespace AspisV2Client -dest "$out/raw" -subdir AspisV2Client \
    -split-files "$out/out.llbc"
sha256sum raw/AspisV2Client/*.lean > raw.sha256
cmp raw.sha256 "$v2/clientproof4/raw.sha256"
sed -n '/^def f5w24_prover.WorkerScratch24.new$/,/^$/p' raw/AspisV2Client/Funs.lean |
  diff - <(sed -n '/^def f5w24_prover.WorkerScratch24.new$/,/^$/p' "$v2/clientproof4/ClientConstructor.lean")
