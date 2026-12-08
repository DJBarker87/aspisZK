#!/usr/bin/env bash
# Reproducible Charon + Aeneas emission recipe for WrapD (aspis-wallet browser wrapper,
# flag form: --cfg=target_arch="wasm32").
#
# Expected environment variables:
#   SRC_DIR          Path to clean checkout of archive wip/demo-wallet-wrap at cf78a80c7ce892a0ef0187e4b1ecf644d1e76844
#   OUT_DIR          Output directory (will create $OUT_DIR/C/out.llbc and $OUT_DIR/raw/WrapD/*.lean)
#   OFFLOADS         Base directory holding pinned toolchain binaries (optional if TOOLCHAIN_BIN is set)
#   TOOLCHAIN_BIN    Directory containing charon, charon-driver, aeneas
#                    (default: $OFFLOADS/codex-pc-prov-p4x-20261110/PCWH_T004_out/bin)
#   CARGO_TARGET_DIR Cargo target directory (default: $OUT_DIR/charon-target)
#   RUSTUP_TOOLCHAIN Rust toolchain name (default: nightly-2026-09-17)
#   CARGO_HOME       Optional Cargo home (default: $HOME/.cargo)
#
# No source overlay is applied. No host user name, IP address, or home path is hardcoded.

set -euo pipefail

: "${SRC_DIR:?SRC_DIR must be set to a clean checkout of cf78a80c7ce892a0ef0187e4b1ecf644d1e76844}"
: "${OUT_DIR:?OUT_DIR must be set}"

TOOLCHAIN_BIN="${TOOLCHAIN_BIN:-${OFFLOADS:?OFFLOADS or TOOLCHAIN_BIN must be set}/codex-pc-prov-p4x-20261110/PCWH_T004_out/bin}"
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$OUT_DIR/charon-target}"
RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-nightly-2026-09-17}"
CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}"

SRC_DIR="$(cd "$SRC_DIR" && pwd)"
mkdir -p "$OUT_DIR/C" "$OUT_DIR/raw"
OUT_DIR="$(cd "$OUT_DIR" && pwd)"

sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

# Verify pinned translator binaries
EXPECTED_CHARON="57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851"
EXPECTED_DRIVER="6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845"
EXPECTED_AENEAS="230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91"

ACTUAL_CHARON="$(sha256_of "$TOOLCHAIN_BIN/charon")"
ACTUAL_DRIVER="$(sha256_of "$TOOLCHAIN_BIN/charon-driver")"
ACTUAL_AENEAS="$(sha256_of "$TOOLCHAIN_BIN/aeneas")"

test "$ACTUAL_CHARON" = "$EXPECTED_CHARON" || { echo "charon sha256 mismatch: $ACTUAL_CHARON" >&2; exit 2; }
test "$ACTUAL_DRIVER" = "$EXPECTED_DRIVER" || { echo "charon-driver sha256 mismatch: $ACTUAL_DRIVER" >&2; exit 2; }
test "$ACTUAL_AENEAS" = "$EXPECTED_AENEAS" || { echo "aeneas sha256 mismatch: $ACTUAL_AENEAS" >&2; exit 2; }

LOCK_FILE="$SRC_DIR/crates/aspis-wallet/Cargo.lock"
LOCK_BEFORE="$(sha256_of "$LOCK_FILE")"

# Clean environment matching the committed recipe, with deterministic path remapping.
# rustc evaluates --remap-path-prefix in last-match-wins order, so $HOME=<HOME>
# precedes $SRC_DIR=<SOURCE_TREE> so crate paths always remap to <SOURCE_TREE>.
unset RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS \
      CHARON_TOOLCHAIN_IS_IN_PATH CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS

export PATH="$CARGO_HOME/bin:/usr/bin:/bin"
export RUSTUP_TOOLCHAIN
export CARGO_TARGET_DIR
export CARGO_NET_OFFLINE="true"
export CARGO_BUILD_JOBS="1"
export RAYON_NUM_THREADS="1"
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS="2"
export RUSTFLAGS="-Zthreads=1 -C link-arg=-Wl,--threads=1 --remap-path-prefix=$HOME=<HOME> --remap-path-prefix=$SRC_DIR=<SOURCE_TREE>"

OPAQUE_TYPES=(
  "aspis_r1_cost_probe::prover::MaskedFixtureAudit"
  "aspis_statement::pool_v1::pair_terminal::PoolV1PairVerifierTransportErrorV1"
  "aspis_statement::pool_v1::pair_terminal::PoolV1PairVerifiedAfterstateV1"
  "aspis_statement::pool_v1::payment_relation::PoolV1WithdrawalPublicV1"
  "aspis_statement::pool_v1::payment_relation::PoolV1PrivateTransferPublicV1"
  "aspis_statement::pool_v1::pair_tree_profile::PoolV1PairLiveSnapshotV1"
  "aspis_statement::pool_v1::pair_forest_trace::PoolV1PairForestTraceV1"
  "aspis_z4b_probe::probe::z9::z9b::z9c::z9d::z9e::R1PublicChallenges"
  "aspis_prover::state_only_entropy::StateOnlyAttemptEntropyError"
  "aspis_prover::state_only_entropy::StateOnlyAttemptSecrets"
  "aspis_core::field::wide_exact::WideExact"
  "aspis_core::field::M31"
  "aspis_core::field::CM31"
  "aspis_core::field::QM31"
  "aspis_statement::state_only_trace::StateOnlyTraceFoundation"
  "aspis_statement::pool_v1::pair_trace::PoolV1PairTracePublicOutputsV1"
  "aspis_statement::pool_v1::pair_trace::PoolV1PairTraceVariantV1"
)

CHARON_ARGS=(
  cargo
  --preset aeneas
  --mir built
  --sysroot default
  '--rustc-arg=--cfg=target_arch="wasm32"'
  --rustc-arg=-Aexplicit_builtin_cfgs_in_flags
  "--rustc-arg=--remap-path-prefix=$HOME=<HOME>"
  "--rustc-arg=--remap-path-prefix=$SRC_DIR=<SOURCE_TREE>"
  --include core::option::Option
  --include core::result::Result
  --include core::option::_::ok_or
)

for t in "${OPAQUE_TYPES[@]}"; do
  CHARON_ARGS+=(--opaque "$t")
done

CHARON_ARGS+=(
  --start-from crate::spend::browser_prover::prove_payment_for_publication
  --start-from crate::spend::browser_prover::prove_payment_for_publication_with_digest
  --start-from crate::spend::browser_prover::public_of
  --dest-file "$OUT_DIR/C/out.llbc"
  --
  --manifest-path "$SRC_DIR/crates/aspis-wallet/Cargo.toml"
  --locked
  --offline
  --release
  --lib
  --jobs 1
  --features release-quick
)

cd "$SRC_DIR"
if command -v /usr/bin/time >/dev/null 2>&1; then
  /usr/bin/time -v -o "$OUT_DIR/charon.time" "$TOOLCHAIN_BIN/charon" "${CHARON_ARGS[@]}" >"$OUT_DIR/charon.log" 2>&1
else
  "$TOOLCHAIN_BIN/charon" "${CHARON_ARGS[@]}" >"$OUT_DIR/charon.log" 2>&1
fi

LOCK_AFTER="$(sha256_of "$LOCK_FILE")"
test "$LOCK_BEFORE" = "$LOCK_AFTER" || { echo "Cargo.lock changed during Charon!" >&2; exit 3; }

python3 -c '
import json, sys
doc = json.load(open(sys.argv[1]))
has_err = doc.get("has_errors")
ti = doc.get("target_information")
print(f"LLBC_HAS_ERRORS={has_err}")
print(f"LLBC_TARGET_INFO={json.dumps(ti)}")
if has_err:
    sys.exit(4)
' "$OUT_DIR/C/out.llbc"
echo "LLBC_SHA256=$(sha256_of "$OUT_DIR/C/out.llbc")"

AENEAS_ARGS=(
  -max-recdepth 16384
  -diagnose-translation
  -sequential
  -no-progress-bar
  -backend lean
  -namespace WrapD
  -dest "$OUT_DIR/raw"
  -subdir WrapD
  -split-files
  "$OUT_DIR/C/out.llbc"
)

if command -v /usr/bin/time >/dev/null 2>&1; then
  /usr/bin/time -v -o "$OUT_DIR/aeneas.time" "$TOOLCHAIN_BIN/aeneas" "${AENEAS_ARGS[@]}" >"$OUT_DIR/aeneas.log" 2>&1
else
  "$TOOLCHAIN_BIN/aeneas" "${AENEAS_ARGS[@]}" >"$OUT_DIR/aeneas.log" 2>&1
fi

for f in "$OUT_DIR/raw/WrapD/"*.lean; do
  echo "EMITTED $(basename "$f") $(sha256_of "$f") $(wc -c < "$f" | tr -d ' ')"
done
