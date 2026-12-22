#!/usr/bin/env bash
# Reproducible Charon + Aeneas + Lean 4.36.0-rc2 emission recipe for AspisV2Wrap
# (unmodified `v2-browser-wallet` note/statement-construction wrapper under V2-PIN-5R).
#
# Required environment variables:
#   SRC_DIR          Path to clean checkout at V2-PIN-5R containing v2-browser-wallet/
#   OUT_DIR          New output directory for LLBC, raw emission, logs, and Lean checks
#   ASPIS_TOOLS_BIN  Directory containing pinned charon, charon-driver, aeneas
#   AENEAS_LEAN      Native Aeneas backends/lean tree with compiled objects
#   LEAN_BIN         Lean 4.36.0-rc2 executable
#
# Optional:
#   CARGO_TARGET_DIR Reusable Cargo target directory (default: $OUT_DIR/charon-target)
#   CARGO_BIN        Directory containing cargo/rustup (default: $HOME/.cargo/bin)
#
# No source overlay is applied. Every heavy step runs in a capped systemd scope with swap off.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)

: "${SRC_DIR:?set SRC_DIR to a clean V2-PIN-5R checkout}"
: "${OUT_DIR:?set OUT_DIR to a new output directory}"
: "${ASPIS_TOOLS_BIN:?set ASPIS_TOOLS_BIN}"
: "${AENEAS_LEAN:?set AENEAS_LEAN}"
: "${LEAN_BIN:?set LEAN_BIN}"

SRC_DIR=$(realpath "$SRC_DIR")
mkdir -p "$OUT_DIR/raw"
OUT_DIR=$(realpath "$OUT_DIR")
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$OUT_DIR/charon-target}"
export PATH="${CARGO_BIN:-$HOME/.cargo/bin}:/usr/bin:/bin"

(cd "$ASPIS_TOOLS_BIN" && sha256sum charon charon-driver aeneas) >"$OUT_DIR/tools.sha256"
diff -u "$v2root/extract/tools.sha256" "$OUT_DIR/tools.sha256"

sha256sum "$SRC_DIR/v2-browser-wallet/Cargo.lock" >"$OUT_DIR/lock.sha256"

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
  --include aspis_statement::spend::VALUE_LIMIT \
  --include aspis_core::field \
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
  --opaque aspis_statement::poseidon24::permute_24 \
  --opaque crate::rpc_bridge \
  --opaque crate::envelope_v2 \
  --opaque crate::pq_address_v2 \
  --opaque crate::note_format_v2::hash_to_digest24 \
  --opaque crate::local_payment_v2::prepare_24 \
  --opaque aspis_r1_cost_probe::f5w24_prover::prove_f5w24_attempt \
  --opaque aspis_r1_cost_probe::f5w24_prover::SharedLoPoints \
  --opaque aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved \
  --opaque aspis_statement::pool_v1::f5w24_trace \
  --start-from aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_nonce_store \
  --start-from crate::note_format_v2::NoteOpening24::new \
  --start-from crate::note_format_v2::NoteOpening24::from_digests \
  --start-from crate::note_format_v2::note_matches_spending_key_24 \
  --start-from crate::note_format_v2::construct_deposit_note_24_at \
  --start-from crate::note_format_v2::construct_transfer_outputs_24 \
  --start-from crate::note_format_v2::construct_withdrawal_change_24 \
  --start-from crate::note_format_v2::compute_note_commitment_24 \
  --start-from crate::note_format_v2::derive_note_nullifier_24 \
  --start-from crate::note_format_v2::derive_output_salts_24 \
  --start-from crate::note_format_v2::derive_deposit_salt_24 \
  --start-from crate::note_format_v2::owner_key_from_nullifier_key_24 \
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
print(f"LLBC_FUNS={sum(f is not None for f in doc['translated']['fun_decls'])}")
print(f"LLBC_RAW_SHA256={hashlib.sha256(raw).hexdigest()}")
norm = raw.replace(str(p).encode(), b"out.llbc").replace(src, b"source")
print(f"LLBC_NORM_SHA256={hashlib.sha256(norm).hexdigest()}")
PY

cd "$OUT_DIR"
scope aeneas "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
  -max-recdepth 4096 -backend lean -namespace AspisV2Wrap \
  -dest "$OUT_DIR/raw" -subdir AspisV2Wrap -split-files "$OUT_DIR/out.llbc"

sha256sum raw/AspisV2Wrap/*.lean >"$OUT_DIR/raw.sha256"
cat "$OUT_DIR/raw.sha256"
python3 "$v2root/extract/inventory.py" raw/AspisV2Wrap >"$OUT_DIR/boundaries.txt"
cat "$OUT_DIR/boundaries.txt"
if grep -E '^(sorry|axiom|opaque) [1-9]' "$OUT_DIR/boundaries.txt"; then
  echo "Unexpected sorry/axiom/opaque in emitted files" >&2
  exit 1
fi
echo "=== AspisV2Wrap emission complete ==="
