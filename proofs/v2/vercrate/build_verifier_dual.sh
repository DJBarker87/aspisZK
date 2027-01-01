#!/usr/bin/env bash
# Dual-source Verifier build and Charon/Aeneas emission recipe for V2-PIN-10 (VERCRATE-FULL).
#
# Reuses the pin10rc vendored/registry dual-source mechanism (`SOLMATH_FIELDS_SOURCE=vendored|registry`)
# with path remapping so both vendored and registry modes produce byte-identical sBPF v3 verifier ELFs
# and byte-identical `AspisV2` Charon/Aeneas translations (with `solmath_fields` included once).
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
#   SOLMATH_FIELDS_SOURCE=vendored bash docs/v2-128/vercrate/build_verifier_dual.sh SRC_IN OUT_DIR [--emit] [--no-sbf]
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

SRC_IN=$(realpath "${1:?path to overlaid verifier source tree}")
OUT_DIR=$(realpath -m "${2:?output directory}")
shift 2

DO_EMIT=0
DO_SBF=1
while [[ $# -gt 0 ]]; do
  case "$1" in
    --emit) DO_EMIT=1; shift ;;
    --no-sbf) DO_SBF=0; shift ;;
    *) echo "unknown option: $1" >&2; exit 2 ;;
  esac
done

HERE=$(cd "$(dirname "$0")" && pwd)
SOURCE_MODE="${SOLMATH_FIELDS_SOURCE:-vendored}"
CRATE_VER="${SOLMATH_FIELDS_VERSION:-0.1.0}"
CRATE_SHA="${SOLMATH_FIELDS_CHECKSUM:-}"
MIRROR="${SOLMATH_FIELDS_MIRROR:-}"
OFFLINE="${SOLMATH_FIELDS_OFFLINE:-1}"

case "$SOURCE_MODE" in
  vendored|registry) ;;
  *) echo "SOLMATH_FIELDS_SOURCE must be vendored or registry, got: $SOURCE_MODE" >&2; exit 2 ;;
esac

if [[ "$SOURCE_MODE" == "registry" && -z "$CRATE_SHA" ]]; then
  echo "SOLMATH_FIELDS_CHECKSUM is required when SOLMATH_FIELDS_SOURCE=registry" >&2
  exit 2
fi

mkdir -p "$OUT_DIR" "$OUT_DIR/logs"
WORK_SRC="$OUT_DIR/src-verifier-$SOURCE_MODE"
rm -rf "$WORK_SRC" "$OUT_DIR/elf" "$OUT_DIR/tgt-sbf"
cp -a "$SRC_IN" "$WORK_SRC"

if [[ "$SOURCE_MODE" == "registry" ]]; then
  rm -rf "$WORK_SRC/crates/solmath-fields"
  python3 -B "$HERE/switch_verifier_to_crates_io.py" "$WORK_SRC" \
    --version "$CRATE_VER" --checksum "$CRATE_SHA"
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

OFFLINE_FLAG=""
[[ "$OFFLINE" == "1" ]] && OFFLINE_FLAG="--offline"

if [[ "$DO_SBF" -eq 1 ]]; then
  # Ensure cdylib-only crate-type for Profile N sBPF v3 reproducibility.
  WORK_CDYLIB="$OUT_DIR/src-verifier-cdylib-$SOURCE_MODE"
  rm -rf "$WORK_CDYLIB"
  cp -a "$WORK_SRC" "$WORK_CDYLIB"
  python3 -B - "$WORK_CDYLIB/programs/r1-cost-probe/Cargo.toml" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
s = p.read_text()
old = 'crate-type = ["cdylib", "lib"]'
if old in s:
    p.write_text(s.replace(old, 'crate-type = ["cdylib"]', 1))
PY

  mkdir -p "$OUT_DIR/elf"
  (
    cd "$WORK_CDYLIB"
    export PATH="$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH"
    export CARGO_TARGET_DIR="$OUT_DIR/tgt-sbf"
    export CARGO_PROFILE_RELEASE_LTO=fat
    export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
    export CARGO_PROFILE_RELEASE_OPT_LEVEL=2
    unset RUSTFLAGS
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$OUT_DIR/logs/sbf_verifier_$SOURCE_MODE.time" \
      cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml \
        --sbf-out-dir "$OUT_DIR/elf" \
        --features aspis \
        --tools-version v1.57 --arch v3 $OFFLINE_FLAG -j 2 -- --locked \
      >"$OUT_DIR/logs/sbf_verifier_$SOURCE_MODE.log" 2>&1
  )
  rm -rf "$OUT_DIR/tgt-sbf"

  SO="$OUT_DIR/elf/aspis_r1_cost_probe_program.so"
  ELF_SHA=$(sha256sum "$SO" | awk '{print $1}')
  ELF_BYTES=$(stat -c %s "$SO")
  FRAME_DIAGS=$(grep -c "overflows the maximum allowed frame space" "$OUT_DIR/logs/sbf_verifier_$SOURCE_MODE.log" || true)
  echo "VERIFIER_ELF ($SOURCE_MODE): bytes=$ELF_BYTES sha256=$ELF_SHA frame_diags=$FRAME_DIAGS"
  printf '%s\t%s\t%s\t%s\t%s\n' "$SOURCE_MODE" "aspis_r1_cost_probe_program.so" "$ELF_BYTES" "$ELF_SHA" "$FRAME_DIAGS" > "$OUT_DIR/elf.tsv"
fi

if [[ "$DO_EMIT" -eq 1 ]]; then
  : "${ASPIS_TOOLS_BIN:?ASPIS_TOOLS_BIN must be set when --emit is passed}"
  EMIT_DIR="$OUT_DIR/emit-verifier-$SOURCE_MODE"
  rm -rf "$EMIT_DIR" "$OUT_DIR/tgt-charon"
  mkdir -p "$EMIT_DIR/raw"

  # Ensure ["cdylib", "lib"] for Charon --lib extraction.
  WORK_LIB="$OUT_DIR/src-verifier-lib-$SOURCE_MODE"
  rm -rf "$WORK_LIB"
  cp -a "$WORK_SRC" "$WORK_LIB"
  python3 -B - "$WORK_LIB/programs/r1-cost-probe/Cargo.toml" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
s = p.read_text()
old = 'crate-type = ["cdylib"]'
if old in s:
    p.write_text(s.replace(old, 'crate-type = ["cdylib", "lib"]', 1))
PY

  EXTRA=(
    --include aspis_r1_cost_probe --include aspis_statement --include aspis_core
    --include solmath_fields
    --include core::option::_::ok_or
    --opaque crate::r1_pool_adapter::write_zero_data
    --opaque crate::r1_pool_adapter::write_lamports
    --opaque crate::r1_pool_adapter::pool_program_id
    --opaque crate::r1_pool_adapter::registry_program_id
    --opaque crate::r1_pool_adapter_w24::pool_program_id
    --opaque crate::r1_pool_adapter_w24::registry_program_id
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
    cd "$WORK_LIB"
    export PATH="$HOME/.cargo/bin:/usr/bin:/bin"
    unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID
    export RUSTUP_TOOLCHAIN=nightly-2026-09-17
    export CARGO_TARGET_DIR="$OUT_DIR/tgt-charon"
    [[ "$OFFLINE" == "1" ]] && export CARGO_NET_OFFLINE=true || unset CARGO_NET_OFFLINE
    export CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=1
    export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
    export RUSTFLAGS="-Zthreads=1 -C link-arg=-Wl,--threads=1 $REMAP"

    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$OUT_DIR/logs/charon_verifier_$SOURCE_MODE.time" \
      "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
        --include core::option::Option --include core::result::Result \
        --start-from crate::process_r1_cost_probe_instruction "${EXTRA[@]}" \
        --dest-file "$EMIT_DIR/out.llbc" \
        -- --manifest-path "$PWD/programs/r1-cost-probe/Cargo.toml" \
        --locked $OFFLINE_FLAG --release --lib --jobs 2 --features aspis \
      >"$OUT_DIR/logs/charon_verifier_$SOURCE_MODE.log" 2>&1

    cd "$EMIT_DIR"
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$OUT_DIR/logs/aeneas_verifier_$SOURCE_MODE.time" \
      "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
        -max-recdepth 4096 -backend lean -namespace AspisV2 -dest "$EMIT_DIR/raw" -subdir AspisV2 -split-files "$EMIT_DIR/out.llbc" \
      >"$OUT_DIR/logs/aeneas_verifier_$SOURCE_MODE.log" 2>&1
  )
  rm -rf "$OUT_DIR/tgt-charon"
  sha256sum "$EMIT_DIR/raw/AspisV2/"*.lean | tee "$EMIT_DIR/raw.sha256"
fi
