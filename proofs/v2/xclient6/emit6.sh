#!/usr/bin/env bash
# V2-PIN-6 / client R12: emit the AspisV2Client translation from the R12 closure.
# Args: clean export of the release tree (xclient/checkout.sh output), unused output directory, private Charon cache.
#
# The emission input of the V2-PIN-5 client translation is the release tree itself (xclient/closure_check.py: the
# 419 files of aspis-core, aspis-statement, aspis-prover, aspis-r1-cost-probe and Cargo.toml are byte-identical).
# For V2-PIN-6 the input is that tree with the statement overlay `pin18/v2_pin6.py --mode prover` (statement crate
# and struct-literal sites only: `expiry_slot` in the two statement structures, `encode`, `decode`, the accessor).
# The client R12 wallet edits (`--mode client`) change the same crate files and in addition files outside the
# translated crates; xclient6/closure_check6.py compares the two.
set -euo pipefail
here6=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here6/../xclient/common.sh"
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
python3 -B "$here6/closure_check6.py" "$tree" --release-tree >/dev/null
mkdir "$out/source"
cp -R "$tree/." "$out/source/"
cd "$out/source"
python3 -B "$v2/pin18/v2_pin6.py" . --mode prover > "$out/overlay.log"
sha256sum Cargo.toml Cargo.lock crates/aspis-statement/src/{poseidon24,pool_v1/f5w24_trace,pool_v1/f5w24_types}.rs \
    crates/aspis-r1-cost-probe/src/f5w24_prover.rs > "$out/candidate.sha256"
if [[ -f "$here6/candidate.sha256" ]]; then cmp "$here6/candidate.sha256" "$out/candidate.sha256"; fi
python3 -B "$here6/closure_check6.py" "$out/source" --manifest-only
source "$here/roots.sh"
scope charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
    --include core::option::Option --include core::result::Result --include core::option::_::ok_or \
    --include aspis_r1_cost_probe --include aspis_statement --include aspis_core --include aspis_prover \
    --opaque aspis_prover::host_hashv --opaque aspis_prover::state_only_hiding::volatile_store \
    --opaque crate::speed_kernels::sha256_fast::sha256 "${roots[@]}" --dest-file "$out/out.llbc" \
    -- --manifest-path "$PWD/crates/aspis-r1-cost-probe/Cargo.toml" --locked --offline --release \
    --lib --jobs 3 --features r1p-check,aspis
sha256sum --quiet -c "$out/candidate.sha256"
scope inventory python3 -B "$here/llbc.py" "$out/out.llbc"
cd "$out"
scope aeneas "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
    -max-recdepth 4096 -backend lean -namespace AspisV2Client -dest "$out/raw" -subdir AspisV2Client \
    -split-files "$out/out.llbc"
sha256sum raw/AspisV2Client/*.lean > raw.sha256
python3 -B "$v2/extract/inventory.py" raw/AspisV2Client > boundaries.txt
if grep -E '^(sorry|axiom|opaque) [1-9]' boundaries.txt; then exit 1; fi
for file in raw.sha256 boundaries.txt inventory.log; do
    if [[ -f "$here6/$file" ]]; then cmp "$here6/$file" "$file"; fi
done
