#!/bin/bash
# Status: target not yet established
# Time expected in native and SBF compilation, then native program tests.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
D=$W/r2i/results/final-builds-1
mkdir -p "$D"
df -h "$W" > "$D/disk-before.txt"
bash "$W/r2i/bin/fv_frz_tree.sh" r2i/src-7f9d3f9205b 7f9d3f9205bddf0f01ea44f544bc7f3d1c389b1d < "$W/r2i/source-7f9d3f9205b.tar" > "$D/tree.log" || exit 1
cd "$W/r2i/src-7f9d3f9205b"
CARGO_TARGET_DIR="$W/r2i/target/native-7f9d3f9205b" CARGO_BUILD_JOBS=4 cargo +1.94.1 test --release --offline --locked -p aspis-r1-cost-probe-program --features aspis --lib > "$D/program-tests.log" 2>&1
rc=$?; echo "$rc" > "$D/program-tests.exit"
python3 -I "$W/r2i/bin/r2i_test_outcomes.py" "$W/r2i/rounds/21257e92f27/logs/program-tests-deployed.log" "$D/program-tests.log" > "$D/program-tests-compare.log" || exit 1
bash "$W/r2i/bin/fv_frz_build.sh" meas-7f9d3f9205b r2i/src-7f9d3f9205b aspis 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > "$D/measurement.log" 2>&1 || exit 1
bash "$W/r2i/bin/fv_pool_build.sh" pool-7f9d3f9205b r2i/src-7f9d3f9205b > "$D/pool.log" 2>&1 || exit 1
bash "$W/r2i/bin/fv_frz_build.sh" deploy-7f9d3f9205b r2i/src-7f9d3f9205b aspis 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > "$D/deployable.log" 2>&1 || exit 1
for kind in meas pool deploy; do
  elf=aspis_r1_cost_probe_program.so; [ "$kind" = pool ] && elf=aspis_pool.so
  old="$W/r2i/out/$kind-21257e92f27/artifacts/$elf"
  new="$W/r2i/out/$kind-7f9d3f9205b/artifacts/$elf"
  sha256sum "$old" "$new" >> "$D/elfs.sha256"
  if cmp -s "$old" "$new"; then echo "$kind IDENTICAL"; else echo "$kind DIFFERENT"; fi >> "$D/elf-comparison.txt"
done
