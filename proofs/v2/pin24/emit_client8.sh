#!/usr/bin/env bash
# Reproducible Charon + Aeneas + Lean 4.36.0-rc2 strict extraction for AspisV2Client (V2-PIN-8).
# Args: R15+PIN7+PIN8 client tree, unused output directory, Charon Cargo target dir, REPO_V2_DIR.
set -euo pipefail
tree=$(realpath "${1:?client tree}")
mkdir "${2:?output}"
out=$(realpath "$2")
CARGO_TARGET_DIR=$(realpath -m "${3:?cache}")
V=$(realpath "${4:?docs/v2-128 directory}")
export CARGO_TARGET_DIR

: "${ASPIS_TOOLS_BIN:?}" "${LEAN_BIN:?}" "${AENEAS_LEAN:?}"
LEAN_BIN_DIR=$(dirname "$LEAN_BIN")
export PATH="${CARGO_BIN:-$HOME/.cargo/bin}:/usr/bin:/bin"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'
export CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=1

scope() {
  local label=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f '%x\t%e\t%M\t%W' -o "$out/$label.time" "$@" \
    >"$out/$label.log" 2>&1 || { local status=$?; tail -30 "$out/$label.log"; return "$status"; }
  cat "$out/$label.time"
}

(cd "$ASPIS_TOOLS_BIN"; sha256sum charon charon-driver aeneas) | diff - "$V/extract/tools.sha256"

mkdir "$out/source"
cp -a "$tree/Cargo.toml" "$tree/Cargo.lock" "$tree/crates" "$tree/programs" "$out/source/"
if [[ -d "$tree/v2-browser-wallet" ]]; then cp -a "$tree/v2-browser-wallet" "$out/source/"; fi
if [[ -d "$tree/v2-wallet-service" ]]; then cp -a "$tree/v2-wallet-service" "$out/source/"; fi
if [[ -d "$tree/xtask" ]]; then cp -a "$tree/xtask" "$out/source/"; fi
if [[ -d "$tree/history" ]]; then cp -a "$tree/history" "$out/source/"; fi
if [[ -d "$tree/demo-solflare-browser" ]]; then cp -a "$tree/demo-solflare-browser" "$out/source/"; fi
if [[ -d "$tree/.cargo" ]]; then cp -a "$tree/.cargo" "$out/source/"; fi
if [[ -d "$tree/docs" ]]; then cp -a "$tree/docs" "$out/source/"; fi

cd "$out/source"
source "$V/xclient/roots.sh"

scope charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
    --include core::option::Option --include core::result::Result --include core::option::_::ok_or \
    --include aspis_r1_cost_probe --include aspis_statement --include aspis_core --include aspis_prover \
    --opaque aspis_prover::host_hashv --opaque aspis_prover::state_only_hiding::volatile_store \
    --opaque crate::speed_kernels::sha256_fast::sha256 "${roots[@]}" --dest-file "$out/out.llbc" \
    -- --manifest-path "$PWD/crates/aspis-r1-cost-probe/Cargo.toml" --locked --offline --release \
    --lib --jobs 2 --features r1p-check,aspis

scope inventory python3 -B - "$out/out.llbc" <<'PY'
import hashlib, json, os, sys
from pathlib import Path
p = Path(sys.argv[1])
data = p.read_bytes()
doc = json.loads(data)
assert not doc['has_errors']
print(sum(f is not None for f in doc['translated']['fun_decls']), "function declarations")
del doc
print(hashlib.sha256(data).hexdigest(), p.name)
for old, new in [(str(p), 'out.llbc'), (os.getcwd(), 'source')]:
    data = data.replace(old.encode(), new.encode())
print(hashlib.sha256(data).hexdigest(), 'paths normalised')
PY
cat "$out/inventory.log"

cd "$out"
scope aeneas "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
    -max-recdepth 4096 -backend lean -namespace AspisV2Client -dest "$out/raw" -subdir AspisV2Client \
    -split-files "$out/out.llbc"
sha256sum raw/AspisV2Client/*.lean > "$out/raw.sha256"
cat "$out/raw.sha256"
python3 -B "$V/extract/inventory.py" raw/AspisV2Client > "$out/boundaries.txt"
if grep -E '^(sorry|axiom|opaque) [1-9]' "$out/boundaries.txt"; then exit 1; fi

mkdir -p src/AspisV2Client lib/AspisV2Client
printf 'name = "pin8client"\n' > lakefile.toml
lp=$out/lib:$AENEAS_LEAN/.lake/build/lib/lean
for p in "$AENEAS_LEAN"/.lake/packages/*; do lp="$lp:$p/.lake/build/lib/lean"; done
for m in TypesExternal Types FunsExternal Funs; do
    src="raw/AspisV2Client/$m.lean"
    if [[ $m == *External ]]; then src="raw/AspisV2Client/${m}_Template.lean"; fi
    if [[ $m == *External && ! -e "$src" ]]; then continue; fi
    cp "$src" "src/AspisV2Client/$m.lean"
    scope "$m" env LEAN_PATH="$lp" "$LEAN_BIN_DIR/lake" env lean -j1 -M7000 -DElab.async=false -DmaxErrors=100000 \
      -R src -o "lib/AspisV2Client/$m.olean" "src/AspisV2Client/$m.lean"
    printf '%s errors %s\n' "$m" "$(grep -c ': error' "$out/$m.log" || true)"
done
if grep -E ': error|declaration uses .sorry.' "$out"/{Types,Funs}{,External}.log; then
    exit 1
fi
echo "=== client (AspisV2Client) STRICT EXTRACTION + LEAN CHECK PASSED ==="
