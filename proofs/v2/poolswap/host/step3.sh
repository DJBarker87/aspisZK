#!/usr/bin/env bash
# Step 3: PIN-9 base Pool and full-swap Pool ELFs (sBPF v3, tools v1.57), capped.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
S=$W/../poolswap.work/src9
if [ ! -d "$W/src9" ]; then
  rsync -a --exclude target "$S/" "$W/src9/"
  rsync -a "$W/src9/" "$W/src9swap/"
  python3 -B "$W/overlay_poolswap.py" "$W/src9swap" --solmath-src "$W/solmath-fields" | tee "$W/logs/overlay.sha256"
fi
build() { # tag srcdir
  local tag=$1 src=$2 out=$W/elf-$1
  mkdir -p "$out"
  rm -rf "$W/tgt/pool-$tag"
  (cd "$src" && CARGO_TARGET_DIR=$W/tgt/pool-$tag scope sbf_pool_$tag cargo-build-sbf \
     --manifest-path programs/aspis-pool/Cargo.toml --sbf-out-dir "$out" \
     --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint \
     --tools-version v1.57 --arch v3 --offline -j 2 -- --locked)
  rm -f "$out"/*-keypair.json
  grep -c "overflows the maximum allowed frame space" "$W/logs/sbf_pool_$tag.log" >"$out/frame_diags" || true
  (cd "$out" && sha256sum aspis_pool.so && stat -c %s aspis_pool.so && cat frame_diags)
  rm -rf "$W/tgt/pool-$tag"
}
for t in ${@:-pin9 swap}; do
  [ $t = pin9 ] && build pin9 "$W/src9"
  [ $t = swap ] && build swap "$W/src9swap"
done
sha256sum "$W/src9swap/Cargo.lock"
