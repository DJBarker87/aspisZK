#!/usr/bin/env bash
# usage: build_one.sh <variant> <program>   (env CARGO_PROFILE_RELEASE_* set by caller)
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd)
v=$1; p=$2
export PATH=$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH
case $p in
 verifier) m=programs/r1-cost-probe; f="--features aspis";;
 pool) m=programs/aspis-pool; f="--features v7-pair-forest-one-tx-candidate,r1-split-checkpoint";;
 registry) m=programs/aspis-registry; f="";;
 upload) m=programs/aspis-upload; f="";;
esac
out=$W/out/$v/$p; rm -rf "$out" "$W/tgt/$v-$p"; mkdir -p "$out"
export CARGO_TARGET_DIR=$W/tgt/$v-$p
cd $W/${SRC:-source}
/usr/bin/time -f "TIME %e %M %W" -o "$out/time" cargo-build-sbf --manifest-path $m/Cargo.toml --sbf-out-dir "$out" $f --tools-version v1.57 --arch v3 --offline -j 3 -- --locked >"$out/build.log" 2>&1
sha256sum "$out"/*.so >"$out/sha"; stat -c %s "$out"/*.so >>"$out/sha"; cat "$out/time"
rm -rf "$W/tgt/$v-$p"
