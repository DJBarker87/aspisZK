# Status: target not yet established
#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): the host build of the verifier program crate (the build Charon translates:
# native target, features aspis, release profile with overflow checks off, the same deployment ids as the SBF
# build), with the measurement feature f3-digest-log, and its example runner f3_host.
# Usage: f3_build_host.sh <attempt> <tree under W/f3> [RUSTFLAGS]
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3f
A=$1; S=$2; RF=${3:-}
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/aspis-target/host-$A CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4
  ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q)
[ -n "$RF" ] && ENVV+=("RUSTFLAGS=$RF")
CMD=(cargo +1.94.1 build --release --offline --locked -p aspis-r1-cost-probe-program --example f3_host --features aspis,f3-digest-log)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
( cd $F/$S && find crates programs -name '*.rs' -o -name 'Cargo.toml' | sort | xargs sha256sum | sha256sum ) > $OUT/source_tree.sha256
env -i "${ENVV[@]}" rustc +1.94.1 -vV > $OUT/rustc.txt 2>&1
cd $F/$S
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
[ $rc = 0 ] && cp $F/aspis-target/host-$A/release/examples/f3_host $OUT/f3_host && sha256sum $OUT/f3_host > $OUT/bin.sha256
exit $rc
