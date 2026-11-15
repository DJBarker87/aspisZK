#!/bin/bash
# V2G review: SBF builds of the verifier and the Pool of one source tree under W/v2g, with the full build log kept
# (stack-offset messages) and the .so hashes. Recipe copied from evidence/aspis-extraction-20261112/host/fv_emit_sbf.sh
# (verifier: features aspis with the measurement pool/registry ids; Pool: the deployed feature list), changed only in
# the output and target directories (under W/v2g). Runs INSIDE one fv_slot.sh scope.
# Usage: v2g_sbf.sh <commit> ; source tree W/v2g/src-<commit>, outputs W/v2g/out/sbf-<commit>/{verifier,pool}
# Time is expected in compilation (two SBF builds).
set -u
W=/home/dombarker/project-offloads/future-version-20261111
C=$1; S=$W/v2g/src-$C
POOL=37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt; REG=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
O=$W/v2g/out/sbf-$C; mkdir -p $O
rc_all=0
for P in verifier pool; do
  OUT=$O/$P; TD=$W/v2g/target/sbf-$C-$P
  test ! -e $OUT/build.log || { echo "exists: $OUT"; exit 2; }
  mkdir -p $OUT; rm -rf $TD
  if [ $P = verifier ]; then
    ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
      CARGO_TARGET_DIR=$TD CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4
      ASPIS_R1_POOL_PROGRAM_ID=$POOL ASPIS_R1_REGISTRY_PROGRAM_ID=$REG)
    CMD=($T --manifest-path $S/programs/r1-cost-probe/Cargo.toml --sbf-out-dir $OUT/artifacts --features aspis --skip-tools-install --offline -j 4 -- --locked)
  else
    ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
      CARGO_TARGET_DIR=$TD CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4)
    CMD=($T --manifest-path $S/programs/aspis-pool/Cargo.toml --sbf-out-dir $OUT/artifacts --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit --skip-tools-install --offline -j 4 -- --locked)
  fi
  printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
  printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
  ( cd $S && find crates programs -name '*.rs' -o -name 'Cargo.toml' | sort | xargs sha256sum | sha256sum ) > $OUT/source_tree.sha256
  $T --version > $OUT/tool_version.txt 2>&1
  ( cd $S && /usr/bin/time -v -o $OUT/build.time taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}" ) > $OUT/build.log 2>&1
  rc=$?; echo $rc > $OUT/exit
  sha256sum $OUT/artifacts/*.so > $OUT/so.sha256 2>/dev/null
  grep -a 'Stack offset' $OUT/build.log > $OUT/stack.txt
  echo "$P exit $rc stack-messages $(wc -l < $OUT/stack.txt) $(cat $OUT/so.sha256 2>/dev/null)"
  du -sh $TD > $OUT/target-size.txt 2>/dev/null; rm -rf $TD
  [ $rc -eq 0 ] || rc_all=$rc
done
exit $rc_all
