#!/usr/bin/env bash
# One SBF v3 release build in a capped scope.
# usage: sbf_build.sh WORK SRC_DIRNAME OUT_TAG PROGRAM [lto cgu opt]
#   PROGRAM in verifier|pool|registry|upload. Profile triple defaults to the Cargo default (none none none).
#   A fresh CARGO_TARGET_DIR is used and removed afterwards. Output: WORK/out/OUT_TAG/PROGRAM/{*.so,build.log,time,sha,diag}
set -euo pipefail
W=$(realpath "$1"); src=$2; tag=$3; p=$4; lto=${5:-none}; cgu=${6:-none}; opt=${7:-none}
export PATH=$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH
case $p in
 verifier) m=programs/r1-cost-probe; f="--features aspis";;
 pool) m=programs/aspis-pool; f="--features v7-pair-forest-one-tx-candidate,r1-split-checkpoint";;
 registry) m=programs/aspis-registry; f="";;
 upload) m=programs/aspis-upload; f="";;
 *) echo bad program; exit 2;;
esac
[ "$lto" != none ] && export CARGO_PROFILE_RELEASE_LTO=$lto
[ "$cgu" != none ] && export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=$cgu
[ "$opt" != none ] && export CARGO_PROFILE_RELEASE_OPT_LEVEL=$opt
out=$W/out/$tag/$p; rm -rf "$out" "$W/tgt/$tag-$p"; mkdir -p "$out"
export CARGO_TARGET_DIR=$W/tgt/$tag-$p
cd "$W/$src"
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "%e %M %W" -o "$out/time" \
  cargo-build-sbf --manifest-path $m/Cargo.toml --sbf-out-dir "$out" $f --tools-version v1.57 --arch v3 --offline -j 3 -- --locked >"$out/build.log" 2>&1
rm -f "$out"/*-keypair.json
sha256sum "$out"/*.so | sed "s|$out/||" >"$out/sha"; stat -c %s "$out"/*.so >>"$out/sha"
grep -c "overflows the maximum allowed frame space" "$out/build.log" >"$out/diag" || true
echo "$tag $p $(cat "$out/time") sha=$(head -1 "$out/sha" | cut -c1-16) bytes=$(tail -1 "$out/sha") diag=$(cat "$out/diag")"
rm -rf "$W/tgt/$tag-$p"
