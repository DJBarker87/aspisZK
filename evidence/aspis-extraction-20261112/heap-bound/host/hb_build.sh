#!/bin/bash
# Status: target not yet established. Time expected in SBF compilation.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
# First attempt instrumented successfully but metadata lacked auxiliary workspace members.
for part in audit xtask docs; do cp -a "$W/src-cand1/$part" "$D/src-d634/$part"; done
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
cd "$D/src-d634"
for kind in verifier pool; do
  pkg=r1-cost-probe; features=aspis
  if [ "$kind" = pool ]; then pkg=aspis-pool; features=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit; fi
  mkdir -p "$D/elf/$kind"
  env CARGO_TARGET_DIR="$D/target-$kind-d634" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS='-C link-arg=--threads=4' ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q "$T" --manifest-path "$D/src-d634/programs/$pkg/Cargo.toml" --sbf-out-dir "$D/elf/$kind" --features "$features" --skip-tools-install --offline -j 4 -- --locked > "$D/build-$kind.log" 2>&1
  sha256sum "$D/elf/$kind/"*.so
  du -sh "$D/target-$kind-d634"
  rm -rf "$D/target-$kind-d634"
done
