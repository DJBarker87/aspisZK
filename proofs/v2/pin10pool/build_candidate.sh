#!/usr/bin/env bash
# Build script for the V2-PIN-10-POOL candidate:
#   V2-PIN-9 tree + solmath-fields Pool Poseidon2 full swap (vendored crate) + POOLCAP deposit limits
#   + Pool unit-test fixes (ported from v2pin10, #[cfg(test)] and [dev-dependencies] only).
#
# Rebuilds:
#   - Pool ELF twice from clean target dirs with CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 (asserts byte-identity)
#   - Verifier, Registry and Upload ELFs with Profile N (lto=fat, cgu=1, opt-level=2, crate-type=["cdylib"])
#     and asserts byte-identity to the pinned V2-PIN-9 ELFs (6c2b434b, 0ff3ed91, cd59a36c)
#   - Pool host unit tests in release mode with default features and deployed features
#
# Usage:
#   build_candidate.sh WORK_DIR [--pin9-src DIR] [--pin9-src-n DIR] [--repo DIR] [--skip-tests] [--skip-others]
#
# Every Rust/SBF step runs in a capped systemd user scope (MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, -j2).
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

HERE=$(cd "$(dirname "$0")" && pwd)
V2=$(cd "$HERE/.." && pwd)
REPO=$(cd "$V2/../.." && pwd)

WORK=""
PIN9_SRC=""
PIN9_SRC_N=""
SKIP_TESTS=0
SKIP_OTHERS=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --pin9-src) PIN9_SRC=$(realpath "$2"); shift 2 ;;
    --pin9-src-n) PIN9_SRC_N=$(realpath "$2"); shift 2 ;;
    --repo) REPO=$(realpath "$2"); shift 2 ;;
    --skip-tests) SKIP_TESTS=1; shift ;;
    --skip-others) SKIP_OTHERS=1; shift ;;
    -h|--help)
      sed -n '2,18p' "$0"
      exit 0
      ;;
    *)
      if [[ -z "$WORK" ]]; then
        WORK="$1"; shift
      else
        echo "unexpected argument: $1" >&2; exit 2
      fi
      ;;
  esac
done
if [[ -z "$WORK" ]]; then
  echo "usage: $0 WORK_DIR [--pin9-src DIR] [--pin9-src-n DIR] [--repo DIR]" >&2
  exit 2
fi

mkdir -p "$WORK"
WORK=$(realpath "$WORK")
mkdir -p "$WORK/logs" "$WORK/out" "$WORK/tgt"
export PATH="$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH"

RUNS="$WORK/logs/runs.tsv"
if [[ ! -f "$RUNS" ]]; then
  printf 'step\texit\twall_s\tpeak_rss_kib\tswaps\n' > "$RUNS"
fi

cap_run() {
  local tag=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$WORK/logs/$tag.time" "$@" >"$WORK/logs/$tag.log" 2>&1
  local rc=$?
  printf '%s\t%s\n' "$tag" "$(tail -n 1 "$WORK/logs/$tag.time")" >> "$RUNS"
  echo "$tag $(tail -n 1 "$WORK/logs/$tag.time")"
  return $rc
}

# 1. Verify vendored solmath-fields crate against pinned manifest
python3 -B "$V2/swapgates/check_solmath_vendor.py" --vendor-dir "$REPO/crates/solmath-fields" \
  --manifest "$V2/swapgates/solmath-fields-vendor.sha256"

# 2. Prepare combined candidate tree (PIN-9 + full swap + POOLCAP + test-only fixes)
SRC="$WORK/src-pin10pool"
SRCN="$WORK/src-pin10pool-n"
rm -rf "$SRC" "$SRCN"

if [[ -n "$PIN9_SRC" ]]; then
  cp -a "$PIN9_SRC" "$SRC"
else
  # Reconstruct PIN-9 verifier-pool tree from pinned commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc
  TMP_P5="$WORK/tmp-pin5"
  rm -rf "$TMP_P5"
  bash "$V2/pin5/prepare_v2_pin5.sh" "$TMP_P5"
  mv "$TMP_P5/source" "$SRC"
  rm -rf "$TMP_P5"
  python3 -B "$V2/pin18/v2_pin6.py" "$SRC" --mode verifier-pool
  python3 -B "$V2/vaultbump/candidate.py" "$SRC"
  python3 -B "$V2/pin24/overlay.py" "$SRC" verifier-pool
  python3 -B "$V2/pin9/overlay_pin9.py" "$SRC" verifier-pool
fi

# Verify POOLCAP anchors before applying both overlays
python3 -B "$V2/poolcap/overlay_poolcap.py" "$SRC" --check

# Apply full swap (vendored solmath-fields), POOLCAP, and test-only fixes
python3 -B "$V2/poolswap/overlay_poolswap.py" "$SRC" --solmath-src "$REPO/crates/solmath-fields"
python3 -B "$V2/poolcap/overlay_poolcap.py" "$SRC"
python3 -B "$HERE/overlay_pool_tests.py" "$SRC"

# Prepare Profile N copy (crate-type = ["cdylib"] for verifier, registry, upload)
if [[ -n "$PIN9_SRC_N" ]]; then
  cp -a "$PIN9_SRC_N" "$SRCN"
  python3 -B "$V2/poolswap/overlay_poolswap.py" "$SRCN" --solmath-src "$REPO/crates/solmath-fields"
  python3 -B "$V2/poolcap/overlay_poolcap.py" "$SRCN"
  python3 -B "$HERE/overlay_pool_tests.py" "$SRCN"
else
  cp -a "$SRC" "$SRCN"
  python3 -B - "$SRCN" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
for rel in (
    "programs/r1-cost-probe/Cargo.toml",
    "programs/aspis-registry/Cargo.toml",
    "programs/aspis-upload/Cargo.toml",
):
    p = root / rel
    s = p.read_text()
    assert s.count('crate-type = ["cdylib", "lib"]') == 1, rel
    p.write_text(s.replace('crate-type = ["cdylib", "lib"]', 'crate-type = ["cdylib"]', 1))
PY
fi

build_sbf() {
  local tag=$1 src_dir=$2 prog=$3 lto=$4 cgu=$5 opt=$6
  local m f
  case "$prog" in
    pool) m=programs/aspis-pool; f="--features v7-pair-forest-one-tx-candidate,r1-split-checkpoint" ;;
    verifier) m=programs/r1-cost-probe; f="--features aspis" ;;
    registry) m=programs/aspis-registry; f="" ;;
    upload) m=programs/aspis-upload; f="" ;;
    *) echo "bad program: $prog" >&2; exit 2 ;;
  esac
  local out="$WORK/out/$tag"
  local tgt="$WORK/tgt/$tag"
  rm -rf "$out" "$tgt"
  mkdir -p "$out"
  (
    cd "$src_dir"
    export CARGO_TARGET_DIR="$tgt"
    [[ "$lto" != none ]] && export CARGO_PROFILE_RELEASE_LTO="$lto"
    [[ "$cgu" != none ]] && export CARGO_PROFILE_RELEASE_CODEGEN_UNITS="$cgu"
    [[ "$opt" != none ]] && export CARGO_PROFILE_RELEASE_OPT_LEVEL="$opt"
    cap_run "sbf_$tag" cargo-build-sbf --manifest-path "$m/Cargo.toml" \
      --sbf-out-dir "$out" $f --tools-version v1.57 --arch v3 --offline -j 2 -- --locked
  )
  local so
  so=$(ls "$out"/*.so)
  local h sz diag
  h=$(sha256sum "$so" | awk '{print $1}')
  sz=$(stat -c %s "$so")
  diag=$(grep -c "overflows the maximum allowed frame space" "$WORK/logs/sbf_$tag.log" || true)
  printf '%s\t%s\t%s\t%s\t%s\n' "$tag" "$(basename "$so")" "$sz" "$h" "$diag" >> "$WORK/out/elfs.tsv"
  echo "ELF $tag: $(basename "$so") bytes=$sz sha256=$h frame_diags=$diag"
  rm -rf "$tgt"
}

printf 'tag\tartifact\tbytes\tsha256\tframe_diags\n' > "$WORK/out/elfs.tsv"

# 3. Two clean Pool builds with codegen-units = 1 (must be byte-identical)
build_sbf pool_cgu1_r1 "$SRC" pool none 1 none
build_sbf pool_cgu1_r2 "$SRC" pool none 1 none
H1=$(sha256sum "$WORK/out/pool_cgu1_r1/aspis_pool.so" | awk '{print $1}')
H2=$(sha256sum "$WORK/out/pool_cgu1_r2/aspis_pool.so" | awk '{print $1}')
if [[ "$H1" != "$H2" ]]; then
  echo "FAIL: clean Pool builds differ: $H1 vs $H2" >&2
  exit 1
fi
echo "PASS: two clean Pool CGU=1 builds byte-identical ($H1)"

# 4. Rebuild Verifier, Registry, Upload with Profile N and verify PIN-9 byte-identity
if [[ "$SKIP_OTHERS" -eq 0 ]]; then
  build_sbf verifier_n "$SRCN" verifier fat 1 2
  build_sbf registry_n "$SRCN" registry fat 1 2
  build_sbf upload_n   "$SRCN" upload   fat 1 2

  HV=$(sha256sum "$WORK/out/verifier_n/aspis_r1_cost_probe_program.so" | awk '{print $1}')
  HR=$(sha256sum "$WORK/out/registry_n/aspis_registry.so" | awk '{print $1}')
  HU=$(sha256sum "$WORK/out/upload_n/aspis_upload.so" | awk '{print $1}')

  PIN9_V="6c2b434b02113628b7ffd8d248ab88d3a7f59c4494db09327fc4aeb37256e447"
  PIN9_R="0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328"
  PIN9_U="cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f"

  [[ "$HV" == "$PIN9_V" ]] || { echo "FAIL verifier: got $HV expected $PIN9_V" >&2; exit 1; }
  [[ "$HR" == "$PIN9_R" ]] || { echo "FAIL registry: got $HR expected $PIN9_R" >&2; exit 1; }
  [[ "$HU" == "$PIN9_U" ]] || { echo "FAIL upload: got $HU expected $PIN9_U" >&2; exit 1; }
  echo "PASS: Verifier, Registry, and Upload match V2-PIN-9 byte-for-byte"
fi

# 5. Pool unit tests (default features and deployed features)
if [[ "$SKIP_TESTS" -eq 0 ]]; then
  TGT_UNIT="$WORK/tgt/unit-pool"
  (
    cd "$SRC"
    export CARGO_TARGET_DIR="$TGT_UNIT"
    cap_run unit_default cargo test -p aspis-pool --release --offline --locked -j 2
    cap_run unit_deployed cargo test -p aspis-pool --release --offline --locked -j 2 \
      --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint
  )
  grep -E "^test result:" "$WORK/logs/unit_default.log" "$WORK/logs/unit_deployed.log"
fi
