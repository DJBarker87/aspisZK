# Status: target not yet established
#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): one harness binary of the tree's tools/r1-cost-probe crate (its own Cargo.lock,
# --locked, offline, LiteSVM 0.16.0 / agave 4.2.1).
# Usage: f3_build_tools2.sh <attempt> <tree under W/f3> <bin>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3f
A=$1; S=$2; BIN=$3
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/target/tools-$S CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4)
CMD=(cargo +1.94.1 build --release --offline --locked --bin $BIN)
if [ "$BIN" = f3_pool_sbf ]; then CMD+=(--bin f3_specs); fi
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
cd $F/$S/tools/r1-cost-probe
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
[ $rc = 0 ] && cp $F/target/tools-$S/release/$BIN $OUT/$BIN && sha256sum $OUT/$BIN > $OUT/bin.sha256
if [ $rc = 0 ] && [ "$BIN" = f3_pool_sbf ]; then cp $F/target/tools-$S/release/f3_specs $OUT/f3_specs; sha256sum $OUT/f3_specs >> $OUT/bin.sha256; fi
exit $rc
