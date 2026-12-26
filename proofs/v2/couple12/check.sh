#!/usr/bin/env bash
# Reproduce the COUPLE12 compile on BUILD_HOST.  Requires a finished unified cone (cone_build10.py)
# so that CONE_LEAN_PATH (its colon-separated lib directories, read-only) contains compose, funds11
# and funds12.{CanonicalOffer,CpiContext}.  Writes only into WORK_DIR (fresh).
set -uo pipefail
REPO_ROOT="${REPO_ROOT:-$(cd "$(dirname "$0")/../../.." && pwd)}"
WORK_DIR="${WORK_DIR:?fresh scratch directory}"
CONE_LEAN_PATH="${CONE_LEAN_PATH:?lib directories of the unified cone, colon separated}"
CONE_PIN5_SRC="${CONE_PIN5_SRC:?staged pin5_above10/src (B12P16SimOracle/SimTape/SimSound)}"
CONE_LIB="${CONE_LIB:?the cone's shared object directory holding funds12/CanonicalOffer.olean, CpiContext.olean}"
LEAN_BIN="${LEAN_BIN:-lean}"
bash "$REPO_ROOT/docs/v2-128/pin_check5.sh" "$REPO_ROOT" || exit 1
mkdir -p "$WORK_DIR"/{src/couple12,src/funds12,lib/couple12,lib/funds12,logs}
python3 -B "$REPO_ROOT/docs/v2-128/couple12/gen_simoracle12.py" "$CONE_PIN5_SRC" "$WORK_DIR/src/couple12/SimOracle12.lean"
cmp "$WORK_DIR/src/couple12/SimOracle12.lean" "$REPO_ROOT/docs/v2-128/couple12/SimOracle12.lean" || exit 1
cp "$REPO_ROOT/docs/v2-128/couple12/World12.lean" "$WORK_DIR/src/couple12/"
cp "$REPO_ROOT/docs/v2-128/funds12/"*.lean "$WORK_DIR/src/funds12/"
# funds12.* resolves to the first search-path directory that holds the root `funds12`: link the two
# upstream objects into our own funds12 root instead of writing through to the cone's lib/.
for f in CanonicalOffer CpiContext; do ln -sf "$CONE_LIB/funds12/$f.olean" "$WORK_DIR/lib/funds12/$f.olean"; done
export LEAN_PATH="$WORK_DIR/lib:$CONE_LEAN_PATH"
cd "$WORK_DIR"
for m in couple12/SimOracle12 couple12/World12 funds12/VariableRedirect funds12/ComposedSoundness \
         funds12/Step3Discharge funds12/Isolation; do
  /usr/bin/time -f "$m wall=%e s peakRSS=%M KB swaps=%W" \
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    $LEAN_BIN -j1 -M7000 -DElab.async=false --root=src -o "lib/$m.olean" "src/$m.lean" \
    >"logs/$(echo $m | tr / _).log" 2>&1
  echo "exit=$? $m"
done
