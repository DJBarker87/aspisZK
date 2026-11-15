# Status: target not yet established
#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): the Pool built with the recipe of W/fv_pool_build.sh (cargo-build-sbf 3.1.13, -j 4,
# --locked, offline, the same CARGO_* environment), from a tree under W/f3, with the given feature list, into
# W/f3/out/<attempt> with its own target directory.
# Usage: f3_build_pool_sbf.sh <attempt> <tree under W/f3> <features>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3f
A=$1; S=$2; FEATURES=$3
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/target/sbf-$A CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4)
CMD=($T --manifest-path $F/$S/programs/aspis-pool/Cargo.toml --sbf-out-dir $OUT/artifacts --features $FEATURES --skip-tools-install --offline -j 4 -- --locked)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
( cd $F/$S && find crates/aspis-core crates/aspis-statement programs/aspis-pool -name '*.rs' -o -name 'Cargo.toml' | sort | xargs sha256sum; sha256sum Cargo.lock Cargo.toml ) > $OUT/source_files.sha256
$T --version > $OUT/tool_version.txt 2>&1
cd $F/$S
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
sha256sum $OUT/artifacts/*.so > $OUT/so.sha256 2>/dev/null
ls -l $OUT/artifacts/*.so > $OUT/so.size 2>/dev/null
cat $OUT/so.sha256
exit $rc
