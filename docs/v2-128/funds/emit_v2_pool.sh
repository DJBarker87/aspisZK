#!/usr/bin/env bash
# Reproducible Charon + Aeneas + Lean 4.36.0-rc2 extraction driver for the Aspis V2 Pool
# (`programs/aspis-pool`, entry `crate::processor::process_instruction`, including `AS8I`,
# `AS8C`, `AS8D`, `ASQ8`, and V2 `ASQ2`).
#
# Usage: emit_v2_pool.sh baseline|strict NEW_DIR
# Style mirrors `docs/v2-128/extract/emit_v2.sh`. Uses record-only tool hashes by default
# (`ASPIS_TOOL_HASHES=record`) and never mutates `V2-PIN-1`.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
mode=${1:?baseline or strict}
mkdir "${2:?new output directory}"
work=$(realpath "$2")
out=$work/emission
mkdir "$out"

: "${ASPIS_TOOLS_BIN:?directory containing charon, charon-driver, aeneas}"
export PATH="${CARGO_BIN:-$HOME/.cargo/bin}:/usr/bin:/bin"
(cd "$ASPIS_TOOLS_BIN" && sha256sum charon charon-driver aeneas) >"$out/tools.sha256"
if [[ ${ASPIS_TOOL_HASHES:-record} != record ]]; then
    diff -u "$v2root/extract/tools.sha256" "$out/tools.sha256"
fi

scope() {
  local label=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f '%x\t%e\t%M\t%W' -o "$out/$label.time" "$@" \
    >"$out/$label.log" 2>&1 || { local status=$?; tail -20 "$out/$label.log"; return "$status"; }
  cat "$out/$label.time"
}

if [[ -n ${V2_SOURCE_TREE:-} ]]; then
    cp -a "$V2_SOURCE_TREE" "$work/source"
else
    bash "$v2root/prepare_v2_record.sh" "$work/tree" >"$out/prepare.log" 2>&1
    mv "$work/tree/source" "$work/source"
fi
cd "$work/source"

if [[ $mode == strict ]]; then
    python3 "$here/pool_rewrite.py" . >"$out/rewrite.log" 2>&1
    sha256sum programs/aspis-pool/src/pair_forest_w24.rs >"$out/rewritten.sha256"
    feats="r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit,aspis-statement/r0,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit"
elif [[ $mode == baseline ]]; then
    feats="v7-pair-forest-one-tx-candidate,r1-split-checkpoint,aspis-statement/r0,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit"
else
    echo "Unknown mode: $mode" >&2
    exit 2
fi

sha256sum Cargo.lock >"$out/lock.sha256"
unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export CARGO_TARGET_DIR="${V2_POOL_CHARON_TARGET:-$work/charon-target}"
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=3 RAYON_NUM_THREADS=1
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'

{
    "$ASPIS_TOOLS_BIN/charon" version
    "$ASPIS_TOOLS_BIN/aeneas" -version
    rustc --version
    cargo --version
} >"$out/versions.txt" 2>&1

scope charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
    --include core::option::Option --include core::result::Result \
    --start-from crate::processor::process_instruction \
    --opaque crate::account_write::write_account_data_v1 \
    --opaque crate::account_write::invoke_copy_v1 \
    --opaque crate::account_write::invoke_copy_two_v1 \
    --opaque crate::account_write::invoke_signed_copy_v1 \
    --opaque crate::account_write::invoke_signed_copy_owner_and_account_v1 \
    --opaque crate::account_write::invoke_signed_copy_two_v1 \
    --opaque solana_rent::Rent \
    --opaque crate::processor::runtime_stack_height_v1 \
    --opaque crate::account_write::invoke_for_return_data_v1 \
    --opaque crate::account_write::transfer_lamports_v1 \
    --include aspis_statement --include aspis_core \
    --dest-file "$out/out.llbc" \
    -- --manifest-path "$PWD/programs/aspis-pool/Cargo.toml" \
    --locked --offline --release --lib --jobs 3 --features "$feats"

sha256sum -c "$out/lock.sha256" >/dev/null
scope inventory python3 - "$out/out.llbc" <<'PY'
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
ns=AspisV2Pool
flags=(-diagnose-translation -sequential -no-progress-bar)
if [[ $mode == strict ]]; then
    label=aeneas
    flags+=(-abort-on-error)
else
    label=diagnose
fi
rc=0
scope "$label" "$ASPIS_TOOLS_BIN/aeneas" "${flags[@]}" \
    -max-recdepth 4096 -backend lean -namespace "$ns" -dest "$out/raw" -subdir "$ns" -split-files "$out/out.llbc" || rc=$?
if ((rc != 0)) && [[ $mode == strict || ! -f raw/$ns/Funs.lean ]]; then exit "$rc"; fi
sha256sum raw/"$ns"/*.lean >"$out/raw.sha256"
cat "$out/raw.sha256"
python3 "$v2root/extract/inventory.py" "raw/$ns" >"$out/boundaries.txt"

if [[ $mode == strict ]]; then
    : "${AENEAS_LEAN:?native backends/lean with compiled objects}"
    : "${LEAN_BIN:?Lean 4.36.0-rc2 executable}"
    sha256sum "$AENEAS_LEAN/.lake/build/lib/lean/Aeneas.olean" | cut -d' ' -f1 >"$out/native.sha256"
    "$LEAN_BIN" --version | tee "$out/lean-version.txt" >>"$out/versions.txt"
    mkdir -p "src/$ns" "lib/$ns"
    lp=$out/lib:$AENEAS_LEAN/.lake/build/lib/lean
    for p in "$AENEAS_LEAN"/.lake/packages/*; do lp="$lp:$p/.lake/build/lib/lean"; done
    for m in TypesExternal Types FunsExternal Funs; do
        src="raw/$ns/$m.lean"
        if [[ $m == *External ]]; then src="raw/$ns/${m}_Template.lean"; fi
        if [[ $m == *External && ! -e "$src" ]]; then continue; fi
        cp "$src" "src/$ns/$m.lean"
        scope "$m" env LEAN_PATH="$lp" "$LEAN_BIN" -j1 -M7000 -DElab.async=false -DmaxErrors=100000 \
          -R src -o "lib/$ns/$m.olean" "src/$ns/$m.lean"
        printf '%s errors %s\n' "$m" "$(grep -c ': error' "$out/$m.log" || true)"
    done
    if grep -E '^(sorry|axiom|opaque) [1-9]' "$out/boundaries.txt" ||
       grep -E ': error|declaration uses .sorry.' "$out"/{Types,Funs}{,External}.log; then
        exit 1
    fi
fi
exit "$rc"
