#!/usr/bin/env bash
# Step 4a: Charon + Aeneas emission of the full-swap Pool with the solmath-fields bodies included.
# Same command as docs/v2-128/pin5/emit_v2_pin5.sh (pool mode, -j2) plus `--include solmath_fields`.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
tag=${1:-swap}; src=$W/src9$( [ "$tag" = swap ] && echo swap )
out=$W/emit-$tag; mkdir -p "$out"
(cd "$ASPIS_TOOLS_BIN" && sha256sum charon charon-driver aeneas) >"$out/tools.sha256"
features="v7-pair-forest-one-tx-candidate,r1-split-checkpoint,aspis-statement/r0,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit"
extra=(--include aspis_statement --include aspis_core)
[ "$tag" = swap ] && extra+=(--include solmath_fields)
extra+=(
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
cd "$src"
sha256sum Cargo.lock >"$out/lock.sha256"
unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR=$W/tgt/charon-$tag
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=1
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'
scope charon_$tag "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
  --include core::option::Option --include core::result::Result \
  --start-from crate::processor::process_instruction "${extra[@]}" \
  --dest-file "$out/out.llbc" \
  -- --manifest-path "$PWD/programs/aspis-pool/Cargo.toml" \
  --locked --offline --release --lib --jobs 2 --features "$features" || { tail -30 $W/logs/charon_$tag.log; exit 1; }
sha256sum -c "$out/lock.sha256" >/dev/null || { echo lock changed; exit 1; }
python3 - "$out/out.llbc" "$src" >"$out/inventory.txt" <<'PY'
import hashlib, json, sys
from pathlib import Path
p = Path(sys.argv[1]); data = p.read_bytes(); doc = json.loads(data)
assert not doc['has_errors']
print(sum(f is not None for f in doc['translated']['fun_decls']), "function declarations")
del doc
print(hashlib.sha256(data).hexdigest(), "out.llbc")
for old, new in [(str(p), 'out.llbc'), (sys.argv[2], 'source')]:
    data = data.replace(old.encode(), new.encode())
print(hashlib.sha256(data).hexdigest(), 'paths normalised')
PY
cat "$out/inventory.txt"
cd "$out"
rm -rf raw
scope aeneas_$tag "$ASPIS_TOOLS_BIN/aeneas" -diagnose-translation -sequential -no-progress-bar -abort-on-error \
  -max-recdepth 4096 -backend lean -namespace AspisV2Pool -dest "$out/raw" -subdir AspisV2Pool -split-files "$out/out.llbc" \
  || { tail -30 $W/logs/aeneas_$tag.log; exit 1; }
sha256sum raw/AspisV2Pool/*.lean | tee raw.sha256
grep -c "^axiom\|^opaque" raw/AspisV2Pool/Funs.lean raw/AspisV2Pool/Types.lean || true
rm -rf "$W/tgt/charon-$tag"
