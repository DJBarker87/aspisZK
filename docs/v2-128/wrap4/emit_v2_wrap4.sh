#!/usr/bin/env bash
# Reproducible Charon + Aeneas Lean 4.36.0-rc2 emission recipe for AspisV2Wrap4
# (V2-PIN-5R8 client-only browser entry path: extends AspisV2Wrap3 to cover
# prepare_24 core orchestration, CanonicalTraceBuilderCore24, Bridge24 transport/
# bulk-8-lane/nonce-reserve cores, NonceProverBackendCore24 / sweep_phase_dispatch_24,
# and the outermost browser_payment_execute_24_{with_mode,host_with_mode} entry).
#
# Required environment variables:
#   SRC_DIR          Path to clean V2-PIN-5R8 checkout containing v2-browser-wallet/
#   OUT_DIR          New output directory for LLBC, raw emission, logs, and receipts
#   ASPIS_TOOLS_BIN  Directory containing pinned charon, charon-driver, aeneas
#
# Optional:
#   CARGO_TARGET_DIR Reusable Cargo target directory (default: $OUT_DIR/charon-target)
#   CARGO_BIN        Directory containing cargo/rustup (default: $HOME/.cargo/bin)
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)

: "${SRC_DIR:?set SRC_DIR to a clean V2-PIN-5R8 checkout}"
: "${OUT_DIR:?set OUT_DIR to a new output directory}"
: "${ASPIS_TOOLS_BIN:?set ASPIS_TOOLS_BIN}"

SRC_DIR=$(realpath "$SRC_DIR")
mkdir -p "$OUT_DIR/raw"
OUT_DIR=$(realpath "$OUT_DIR")
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$OUT_DIR/charon-target}"
export PATH="${CARGO_BIN:-$HOME/.cargo/bin}:/usr/bin:/bin"

(cd "$ASPIS_TOOLS_BIN" && sha256sum charon charon-driver aeneas) >"$OUT_DIR/tools.sha256"
diff -u "$v2root/extract/tools.sha256" "$OUT_DIR/tools.sha256"

sha256sum "$SRC_DIR/Cargo.lock" "$SRC_DIR/v2-browser-wallet/Cargo.lock" >"$OUT_DIR/lock.sha256"

unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export CARGO_TARGET_DIR
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=3 RAYON_NUM_THREADS=1
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS="-Zthreads=1 -C link-arg=-Wl,--threads=1 --remap-path-prefix=$HOME=<HOME> --remap-path-prefix=$SRC_DIR=<SOURCE_TREE>"

scope() {
  local label=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f '%x\t%e\t%M\t%W' -o "$OUT_DIR/$label.time" "$@" \
    >"$OUT_DIR/$label.log" 2>&1 || { local rc=$?; tail -n 30 "$OUT_DIR/$label.log"; return "$rc"; }
  printf '%s\t%s\n' "$label" "$(cat "$OUT_DIR/$label.time")"
}

cd "$SRC_DIR"
scope charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
  '--rustc-arg=--cfg=target_arch="wasm32"' \
  --rustc-arg=-Aexplicit_builtin_cfgs_in_flags \
  "--rustc-arg=--remap-path-prefix=$HOME=<HOME>" \
  "--rustc-arg=--remap-path-prefix=$SRC_DIR=<SOURCE_TREE>" \
  --include core::option::Option \
  --include core::result::Result \
  --include core::option::_::ok_or \
  --include aspis_statement::pool_v1::f5w24_types \
  --include aspis_statement::pool_v1::delivery_digest \
  --include aspis_statement::poseidon24 \
  --include aspis_statement::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK \
  --include aspis_statement::spend::VALUE_LIMIT \
  --include aspis_statement::spend::DOMAIN_OWNER_KEY \
  --include aspis_statement::spend::DOMAIN_NULLIFIER \
  --include aspis_statement::spend::DOMAIN_NOTE \
  --include aspis_r1_cost_probe::f5w24_format::PROOF_BYTES \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::dg24 \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::forest24 \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::find_input \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::root_and_path_24 \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::super_root_siblings_24 \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::live_matches \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::prepare_24 \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::owner_matches \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::locate \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::output \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::salts \
  --include aspis_r1_cost_probe::f5w24_prover::client_wallet::conserves \
  --include aspis_core::field \
  --include aspis_core::digest \
  --include aspis_pq_notes::xwing::XWING_CIPHERTEXT_BYTES \
  --include aspis_pq_notes::xwing::XWING_MLKEM_CIPHERTEXT_BYTES \
  --include aspis_pq_notes::xwing::XWING_X25519_CIPHERTEXT_BYTES \
  --opaque serde_json \
  --opaque wasm_bindgen \
  --opaque getrandom \
  --opaque sha2 \
  --opaque digest \
  --opaque hybrid_array \
  --opaque typenum \
  --opaque crypto_common \
  --opaque base64 \
  --opaque ed25519_dalek \
  --opaque chacha20poly1305 \
  --opaque hkdf \
  --opaque solana_program \
  --opaque aspis_pq_notes \
  --opaque aspis_prover \
  --opaque aspis_pool \
  --opaque aspis_core::digest::LegacyHashFn \
  --opaque crate::pq_address_v2 \
  --opaque crate::rpc_bridge::bridge_call \
  --opaque crate::rpc_bridge::Bridge24::call \
  --opaque crate::rpc_bridge::Bridge24::rpc \
  --opaque crate::rpc_bridge::decode_owned_value \
  --opaque crate::rpc_bridge::reserve_nonce \
  --opaque crate::local_payment_v2::prepare_24 \
  --opaque crate::local_payment_v2::parse_payment_24 \
  --opaque crate::local_payment_v2::HostRawTraceBuilder24 \
  --opaque crate::local_payment_v2::ReadRpcTransportAdapter24 \
  --opaque crate::local_payment_v2::HostPrepareHost24 \
  --opaque crate::browser_payment_v2::run_sweep \
  --opaque crate::browser_payment_v2::sweep \
  --opaque crate::browser_payment_v2::BrowserPayment \
  --opaque crate::browser_payment_v2::WasmNonceStoreDriver \
  --opaque crate::browser_payment_v2::WasmSweepHost \
  --opaque aspis_r1_cost_probe::f5w24_prover::prove_f5w24_attempt \
  --opaque aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_nonce_store \
  --opaque aspis_r1_cost_probe::f5w24_prover::SharedLoPoints \
  --opaque aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved \
  --opaque aspis_statement::pool_v1::f5w24_trace \
  --start-from crate::note_format_v2::HostDigest24 \
  --start-from crate::note_format_v2::NoteOpening24::new \
  --start-from crate::note_format_v2::NoteOpening24::from_digests \
  --start-from crate::note_format_v2::note_matches_spending_key_24 \
  --start-from crate::note_format_v2::derive_identity_key_24_with_digest \
  --start-from crate::note_format_v2::derive_identity_key_24 \
  --start-from crate::note_format_v2::sample_uniform_key_24_with_digest \
  --start-from crate::note_format_v2::construct_deposit_note_24_at \
  --start-from crate::note_format_v2::construct_transfer_outputs_24_with_digest \
  --start-from crate::note_format_v2::construct_withdrawal_change_24_with_digest \
  --start-from crate::note_format_v2::compute_note_commitment_24 \
  --start-from crate::note_format_v2::derive_note_nullifier_24 \
  --start-from crate::note_format_v2::derive_output_salts_24 \
  --start-from crate::note_format_v2::derive_deposit_salt_24 \
  --start-from crate::note_format_v2::owner_key_from_nullifier_key_24 \
  --start-from crate::envelope_v2::delivery_digest_24_with_digest \
  --start-from crate::envelope_v2::delivery_digest_24 \
  --start-from crate::envelope_v2::encode_carrier_24_with_digest \
  --start-from crate::envelope_v2::encode_carrier_24 \
  --start-from crate::rpc_bridge::Bridge24::new \
  --start-from crate::local_payment_v2::validate_owned_account_24 \
  --start-from crate::local_payment_v2::validate_multiple_accounts_len_24 \
  --start-from crate::local_payment_v2::reserve_nonce_accepted_24 \
  --start-from crate::local_payment_v2::fixed_8_lane_order_24 \
  --start-from crate::local_payment_v2::decode_owned_response_24 \
  --start-from crate::local_payment_v2::bridge_read_owned_24 \
  --start-from crate::local_payment_v2::bridge_select_lane_from_8_24 \
  --start-from crate::local_payment_v2::bridge_reserve_nonce_24 \
  --start-from crate::local_payment_v2::check_m31_canonical_24 \
  --start-from crate::local_payment_v2::check_digest24_canonical_24 \
  --start-from crate::local_payment_v2::check_pair_leaf_canonical_24 \
  --start-from crate::local_payment_v2::check_input_witness_canonical_24 \
  --start-from crate::local_payment_v2::check_output_witness_canonical_24 \
  --start-from crate::local_payment_v2::check_snapshot_canonical_24 \
  --start-from crate::local_payment_v2::check_transfer_public_canonical_24 \
  --start-from crate::local_payment_v2::check_withdrawal_public_canonical_24 \
  --start-from crate::local_payment_v2::check_output_lane_matches_24 \
  --start-from crate::local_payment_v2::CanonicalTraceBuilderCore24 \
  --start-from crate::local_payment_v2::assemble_withdrawal_public_24 \
  --start-from crate::local_payment_v2::assemble_transfer_public_24 \
  --start-from crate::local_payment_v2::assemble_and_hash_request_24_with_digest \
  --start-from crate::local_payment_v2::check_bytes32_eq \
  --start-from crate::local_payment_v2::check_carrier_digest_24 \
  --start-from crate::local_payment_v2::check_digest24_eq \
  --start-from crate::local_payment_v2::withdrawal_amount_valid_24 \
  --start-from crate::local_payment_v2::destination_valid_24 \
  --start-from crate::local_payment_v2::bump_hints_plan_24 \
  --start-from crate::local_payment_v2::select_bump_hints_24 \
  --start-from crate::local_payment_v2::prepare_finalize_withdrawal_24_with_digest \
  --start-from crate::local_payment_v2::prepare_finalize_transfer_24_with_digest \
  --start-from crate::local_payment_v2::prepare_payment_core_24_with_digest \
  --start-from crate::local_payment_v2::prepare_payment_core_24_host \
  --start-from crate::browser_payment_v2::select_sweep_mode_24 \
  --start-from crate::browser_payment_v2::sweep_with_host_24 \
  --start-from crate::browser_payment_v2::sweep_phase_dispatch_24 \
  --start-from crate::browser_payment_v2::NonceProverBackendCore24 \
  --start-from crate::browser_payment_v2::ReadyPreparer24 \
  --start-from crate::browser_payment_v2::BrowserPaymentCore24 \
  --start-from crate::browser_payment_v2::prove_payment_for_publication_24_with_digest \
  --start-from crate::browser_payment_v2::browser_payment_new_24_with_digest \
  --start-from crate::browser_payment_v2::browser_payment_new_24_host \
  --start-from crate::browser_payment_v2::browser_payment_new_24_with_mode \
  --start-from crate::browser_payment_v2::browser_payment_new_24_host_with_mode \
  --start-from crate::browser_payment_v2::browser_payment_execute_24_with_mode \
  --start-from crate::browser_payment_v2::browser_payment_execute_24_host_with_mode \
  --start-from aspis_statement::pool_v1::f5w24_types::PaymentPublic24::validate \
  --start-from aspis_statement::pool_v1::f5w24_types::PaymentPublic24::encode \
  --start-from aspis_statement::pool_v1::f5w24_types::PaymentPublic24::decode \
  --start-from aspis_statement::pool_v1::f5w24_types::PairForestTerminalRequest24::encode \
  --start-from aspis_statement::pool_v1::f5w24_types::PairForestTerminalRequest24::decode \
  --start-from aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24::encode_public_bytes \
  --start-from aspis_statement::pool_v1::f5w24_types::PairLeafWitness24::single_output \
  --start-from aspis_statement::pool_v1::f5w24_types::PairLeafWitness24::two_outputs \
  --start-from aspis_statement::pool_v1::f5w24_types::PairLeafWitness24::leaf_digest \
  --start-from aspis_statement::pool_v1::f5w24_types::pair_forest_output_lane_24 \
  --start-from aspis_statement::poseidon24::pair_forest_global_root_24 \
  --dest-file "$OUT_DIR/out.llbc" \
  -- --manifest-path "$SRC_DIR/v2-browser-wallet/Cargo.toml" \
  --locked --offline --release --lib --jobs 3

sha256sum -c "$OUT_DIR/lock.sha256" >/dev/null
python3 - "$OUT_DIR/out.llbc" "$SRC_DIR" <<'PY'
import hashlib, json, sys
from pathlib import Path
p = Path(sys.argv[1])
src = sys.argv[2].encode()
raw = p.read_bytes()
doc = json.loads(raw)
assert not doc["has_errors"], "LLBC has_errors is true"
funs = sum(f is not None for f in doc["translated"]["fun_decls"])
print(f"LLBC_FUNS={funs}")
print(f"LLBC_RAW_SHA256={hashlib.sha256(raw).hexdigest()}")
norm = raw.replace(str(p).encode(), b"out.llbc").replace(src, b"source")
print(f"LLBC_NORM_SHA256={hashlib.sha256(norm).hexdigest()}")
PY

cd "$OUT_DIR"
scope aeneas "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
  -max-recdepth 4096 -backend lean -namespace AspisV2Wrap4 \
  -dest "$OUT_DIR/raw" -subdir AspisV2Wrap4 -split-files "$OUT_DIR/out.llbc"

LC_ALL=C sha256sum raw/AspisV2Wrap4/*.lean | LC_ALL=C sort -k2 >"$OUT_DIR/raw.sha256"
python3 "$v2root/extract/inventory.py" raw/AspisV2Wrap4 >"$OUT_DIR/boundaries.txt"
if grep -E '^(sorry|axiom|opaque) [1-9]' "$OUT_DIR/boundaries.txt"; then
  echo "Unexpected sorry/axiom/opaque in emitted files" >&2
  exit 1
fi
echo "=== AspisV2Wrap4 emission complete ==="
