#!/bin/bash
# Stream C lane sc-heapclosure (tool record, nothing proved). Runs INSIDE one fv_slot.sh scope. One SBF build of a Pool tree
# with the deployed recipe of r2f_pool_build_feat.sh (cargo-build-sbf 3.1.13, deployed features, -j 4, --locked, offline,
# same environment) plus ONLY `-Z emit-stack-sizes` in the target rustflags and RUSTC_BOOTSTRAP=1, so that the linked
# unstripped ELF carries LLVM's .stack_sizes section (the frame size of every function). The stripped output is checked against the
# released ELF's hash (llvm-objcopy --strip-all). Expected time: compilation, a few minutes. The target directory is deleted after.
# Usage: sc_stacksizes_build.sh <label> <source tree dir (W-relative)> <released elf>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; D=$W/sc-heapclosure
L=$1; SRC=$W/$2; REL=$3
OUT=$D/runs/stacksizes-$L; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }; mkdir -p $OUT
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
PT=/home/dombarker/.cache/solana/v1.52/platform-tools/llvm/bin
TD=$D/target-$L
FEATURES=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$TD CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4 -Z emit-stack-sizes" RUSTC_BOOTSTRAP=1 CARGO_BUILD_JOBS=4)
CMD=($T --manifest-path $SRC/programs/aspis-pool/Cargo.toml --sbf-out-dir $OUT/artifacts --features $FEATURES --skip-tools-install --offline -j 4 -- --locked)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt; printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
cd $SRC
taskset --cpu-list ${FV_CPUS:-0-3} env -i "${ENVV[@]}" "${CMD[@]}" > $OUT/build.log 2>&1
rc=$?; echo "build exit $rc" > $OUT/exit.txt; echo "$L build exit $rc"
U=$TD/sbpf-solana-solana/release/aspis_pool.so
if [ -f $U ]; then
  cp $U $OUT/unstripped.so
  $PT/llvm-objcopy --strip-all $OUT/unstripped.so $OUT/stripped.so
  { echo "released  $(sha256sum < $REL | cut -d' ' -f1)"; echo "stripped  $(sha256sum < $OUT/stripped.so | cut -d' ' -f1)"; echo "cargo-out $(sha256sum < $OUT/artifacts/aspis_pool.so | cut -d' ' -f1)"; } > $OUT/hash-check.txt
  rm -f $OUT/stripped.so
  $PT/llvm-readobj --stack-sizes $OUT/unstripped.so > $OUT/stack-sizes.txt 2> $OUT/stack-sizes.err
  echo "stack-sizes exit $? lines $(wc -l < $OUT/stack-sizes.txt)"
fi
grep -a 'Stack offset' $OUT/build.log > $OUT/warnings.txt
du -sh $TD > $OUT/target-size.txt; rm -rf $TD
