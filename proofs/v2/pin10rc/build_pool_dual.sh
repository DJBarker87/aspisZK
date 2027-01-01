#!/usr/bin/env bash
# Dual-source Pool build and Charon/Aeneas emission recipe for V2-PIN-10 RC.
#
# Supports SOLMATH_FIELDS_SOURCE=vendored|registry with byte-identical Pool ELF
# (`d438bf3c9e0187f80fddf850d73fac28d0fc098429d96ba11baf74694607bfa5`, 339,864 B,
# 0 frame diagnostics) and byte-identical `AspisV2Pool` translations (`Types.lean`
# `6c308b5a`, `Funs.lean` `9fed2740`, `TypesExternal_Template.lean` `9afe62cd`,
# `FunsExternal_Template.lean` `04600884`).
#
# Environment variables:
#   SOLMATH_FIELDS_SOURCE=vendored|registry   (default: vendored)
#   SOLMATH_FIELDS_VERSION=0.1.0              (default: 0.1.0)
#   SOLMATH_FIELDS_CHECKSUM=<64-hex>          (required when registry)
#   SOLMATH_FIELDS_MIRROR=<dir>               (optional offline directory source)
#   SOLMATH_FIELDS_OFFLINE=1|0                (default: 1)
#   ASPIS_TOOLS_BIN=<dir>                     (required if --emit is passed)
#
# Usage:
#   SOLMATH_FIELDS_SOURCE=vendored bash docs/v2-128/pin10rc/build_pool_dual.sh SRC_RC OUT_DIR [--emit]
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

SRC_IN=$(realpath "${1:?path to combined V2-PIN-10 RC source tree}")
OUT_DIR=$(realpath -m "${2:?output directory}")
shift 2

DO_EMIT=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --emit) DO_EMIT=1; shift ;;
    *) echo "unknown option: $1" >&2; exit 2 ;;
  esac
done

HERE=$(cd "$(dirname "$0")" && pwd)
V2=$(cd "$HERE/.." && pwd)
SOURCE_MODE="${SOLMATH_FIELDS_SOURCE:-vendored}"
CRATE_VER="${SOLMATH_FIELDS_VERSION:-0.1.0}"
CRATE_SHA="${SOLMATH_FIELDS_CHECKSUM:-82e8b2e649f44a09b300e1d8be231cfe089b2b5edb6491635fe6ef9941e4f354}"
MIRROR="${SOLMATH_FIELDS_MIRROR:-}"
OFFLINE="${SOLMATH_FIELDS_OFFLINE:-1}"

case "$SOURCE_MODE" in
  vendored|registry) ;;
  *) echo "SOLMATH_FIELDS_SOURCE must be vendored or registry, got: $SOURCE_MODE" >&2; exit 2 ;;
esac

mkdir -p "$OUT_DIR" "$OUT_DIR/logs"
WORK_SRC="$OUT_DIR/src-pool-$SOURCE_MODE"
rm -rf "$WORK_SRC" "$OUT_DIR/elf" "$OUT_DIR/tgt-sbf"
cp -a "$SRC_IN" "$WORK_SRC"

if [[ "$SOURCE_MODE" == "registry" ]]; then
  rm -rf "$WORK_SRC/crates/solmath-fields"
  if grep -q 'solmath-fields' "$WORK_SRC/crates/aspis-core/Cargo.toml"; then
    python3 -B "$V2/vercrate/switch_verifier_to_crates_io.py" "$WORK_SRC" \
      --version "$CRATE_VER" --checksum "$CRATE_SHA"
  else
    python3 -B "$V2/swapgates/switch_to_crates_io.py" "$WORK_SRC" \
      --version "$CRATE_VER" --checksum "$CRATE_SHA"
  fi
  if [[ -n "$MIRROR" ]]; then
    MIRROR=$(realpath "$MIRROR")
    mkdir -p "$WORK_SRC/.cargo"
    cat > "$WORK_SRC/.cargo/config.toml" <<TOML
[source.crates-io]
replace-with = "local-vendor"

[source.local-vendor]
directory = "$MIRROR"
TOML
  fi
fi

# Profile N cdylib + fat LTO + CGU=1 removes path-vs-registry crate-hash section
# permutation and eliminates all 28 dead-library frame warnings.
WORK_CDYLIB="$OUT_DIR/src-pool-cdylib-$SOURCE_MODE"
rm -rf "$WORK_CDYLIB"
cp -a "$WORK_SRC" "$WORK_CDYLIB"
python3 -B - "$WORK_CDYLIB/programs/aspis-pool/Cargo.toml" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
s = p.read_text()
old = 'crate-type = ["cdylib", "lib"]'
assert s.count(old) == 1, p
p.write_text(s.replace(old, 'crate-type = ["cdylib"]', 1))
PY

mkdir -p "$OUT_DIR/elf"
OFFLINE_FLAG=""
[[ "$OFFLINE" == "1" ]] && OFFLINE_FLAG="--offline"

(
  cd "$WORK_CDYLIB"
  export PATH="$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH"
  export CARGO_TARGET_DIR="$OUT_DIR/tgt-sbf"
  export CARGO_PROFILE_RELEASE_LTO=fat
  export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
  unset RUSTFLAGS
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$OUT_DIR/logs/sbf_pool_$SOURCE_MODE.time" \
    cargo-build-sbf --manifest-path programs/aspis-pool/Cargo.toml \
      --sbf-out-dir "$OUT_DIR/elf" \
      --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint \
      --tools-version v1.57 --arch v3 $OFFLINE_FLAG -j 2 -- --locked \
    >"$OUT_DIR/logs/sbf_pool_$SOURCE_MODE.log" 2>&1
)
rm -rf "$OUT_DIR/tgt-sbf"

SO="$OUT_DIR/elf/aspis_pool.so"
ELF_SHA=$(sha256sum "$SO" | awk '{print $1}')
ELF_BYTES=$(stat -c %s "$SO")
FRAME_DIAGS=$(grep -c "overflows the maximum allowed frame space" "$OUT_DIR/logs/sbf_pool_$SOURCE_MODE.log" || true)
echo "POOL_ELF ($SOURCE_MODE): bytes=$ELF_BYTES sha256=$ELF_SHA frame_diags=$FRAME_DIAGS"
printf '%s\t%s\t%s\t%s\t%s\n' "$SOURCE_MODE" "aspis_pool.so" "$ELF_BYTES" "$ELF_SHA" "$FRAME_DIAGS" > "$OUT_DIR/elf.tsv"

if [[ "$DO_EMIT" -eq 1 ]]; then
  : "${ASPIS_TOOLS_BIN:?ASPIS_TOOLS_BIN must be set when --emit is passed}"
  EMIT_DIR="$OUT_DIR/emit-pool-$SOURCE_MODE"
  rm -rf "$EMIT_DIR" "$OUT_DIR/tgt-charon"
  mkdir -p "$EMIT_DIR/raw"

  FEATURES="v7-pair-forest-one-tx-candidate,r1-split-checkpoint,aspis-statement/r0,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit"
  EXTRA=(
    --include aspis_statement --include aspis_core --include solmath_fields
    --opaque crate::account_write::write_account_data_v1
    --opaque crate::account_write::invoke_copy_v1
    --opaque crate::account_write::invoke_copy_two_v1
    --opaque crate::account_write::invoke_signed_copy_v1
    --opaque crate::account_write::invoke_signed_copy_owner_and_account_v1
    --opaque crate::account_write::invoke_signed_copy_two_v1
    --opaque solana_rent::Rent
    --opaque crate::processor::runtime_stack_height_v1
    --opaque crate::account_write::invoke_for_return_data_v1
    --opaque crate::account_write::transfer_lamports_v1
  )

  # Last-match-wins path remapping so both vendored and registry modes emit identical
  # Source comments (`crates/solmath-fields/src/...`) with zero host paths.
  REMAP=""
  if [[ "$SOURCE_MODE" == "registry" ]]; then
    if [[ -n "$MIRROR" ]]; then
      REMAP="--remap-path-prefix=$MIRROR=/cargo/registry/src/index.crates.io-1949cf8c6b5b557f --remap-path-prefix=$MIRROR/solmath-fields-$CRATE_VER=crates/solmath-fields"
    else
      CARGO_HOME_DIR="${CARGO_HOME:-$HOME/.cargo}"
      IDX_DIR=$(ls -d "$CARGO_HOME_DIR"/registry/src/index.crates.io-* | head -n 1)
      REMAP="--remap-path-prefix=$IDX_DIR/solmath-fields-$CRATE_VER=crates/solmath-fields"
    fi
  fi

  (
    cd "$WORK_SRC"
    export PATH="$HOME/.cargo/bin:/usr/bin:/bin"
    unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID
    export RUSTUP_TOOLCHAIN=nightly-2026-09-17
    export CARGO_TARGET_DIR="$OUT_DIR/tgt-charon"
    [[ "$OFFLINE" == "1" ]] && export CARGO_NET_OFFLINE=true || unset CARGO_NET_OFFLINE
    export CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=1
    export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
    export RUSTFLAGS="-Zthreads=1 -C link-arg=-Wl,--threads=1 $REMAP"

    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$OUT_DIR/logs/charon_pool_$SOURCE_MODE.time" \
      "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
        --include core::option::Option --include core::result::Result \
        --start-from crate::processor::process_instruction "${EXTRA[@]}" \
        --dest-file "$EMIT_DIR/out.llbc" \
        -- --manifest-path "$PWD/programs/aspis-pool/Cargo.toml" \
        --locked $OFFLINE_FLAG --release --lib --jobs 2 --features "$FEATURES" \
      >"$OUT_DIR/logs/charon_pool_$SOURCE_MODE.log" 2>&1

    cd "$EMIT_DIR"
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$OUT_DIR/logs/aeneas_pool_$SOURCE_MODE.time" \
      "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
        -max-recdepth 4096 -backend lean -namespace AspisV2Pool -dest "$EMIT_DIR/raw" -subdir AspisV2Pool -split-files "$EMIT_DIR/out.llbc" \
      >"$OUT_DIR/logs/aeneas_pool_$SOURCE_MODE.log" 2>&1
  )
  rm -rf "$OUT_DIR/tgt-charon"
  sha256sum "$EMIT_DIR/raw/AspisV2Pool/"*.lean | tee "$EMIT_DIR/raw.sha256"
fi
