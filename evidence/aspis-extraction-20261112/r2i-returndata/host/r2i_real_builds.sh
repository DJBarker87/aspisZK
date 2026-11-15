#!/bin/bash
# Status: target not yet established. Test-only accepted proofs; production ELF identity check.
# Time expected in native/SBF compilation and the named handler comparison.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
D=$W/r2i/results/real-builds-1
mkdir -p "$D"
df -h "$W" > "$D/disk-before.txt"
bash "$W/r2i/bin/fv_frz_tree.sh" r2i/src-f75314f3394 f75314f33946a170d44430cc4575102a6a034b53 < "$W/r2i/source-f75314f3394.tar" > "$D/tree.log"
cd "$W/r2i/src-f75314f3394"
ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q CARGO_TARGET_DIR="$W/r2i/target/native-real-f75314f3394" CARGO_BUILD_JOBS=4 cargo +1.94.1 test --release --offline --locked -p aspis-r1-cost-probe-program --features aspis,no-entrypoint --lib r2i_real_proof_handlers_and_seeded_mutants -- --nocapture > "$D/real-native.log" 2>&1
bash "$W/r2i/bin/fv_frz_build.sh" meas-f75314f3394 r2i/src-f75314f3394 aspis 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > "$D/measurement.log" 2>&1
bash "$W/r2i/bin/fv_pool_build.sh" pool-f75314f3394 r2i/src-f75314f3394 > "$D/pool.log" 2>&1
bash "$W/r2i/bin/fv_frz_build.sh" deploy-f75314f3394 r2i/src-f75314f3394 aspis 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > "$D/deployable.log" 2>&1
for kind in meas pool deploy; do
  elf=aspis_r1_cost_probe_program.so; [ "$kind" = pool ] && elf=aspis_pool.so
  old="$W/r2i/out/$kind-7f9d3f9205b/artifacts/$elf"; new="$W/r2i/out/$kind-f75314f3394/artifacts/$elf"
  sha256sum "$old" "$new" >> "$D/elfs.sha256"
  cmp "$old" "$new"
  echo "$kind IDENTICAL" >> "$D/elf-comparison.txt"
done
