#!/usr/bin/env bash
# devnet-hvzk build 1: v0 programs (build-programs.sh) and devnet sBPFv3 Pool + verifier (build-programs-devnet.sh)
set -uo pipefail
W=$HOME/project-offloads/devhvzk-20261210; TGZ=${1:?tgz}; cd "$W"
rm -rf src; mkdir src; tar -xzf "$TGZ" -C src
export CARGO_BUILD_JOBS=4 PATH=$HOME/.cargo/bin:$HOME/.local/share/solana/install/releases/3.1.13/solana-release/bin:$PATH
cap() { systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0 /usr/bin/time -v "$@"; }
( cd src && cap bash build/programs/build-programs.sh "$W/so-v0" ) > programs-v0.log 2>&1; echo "programs-v0 exit $?"
( cd src && PATH=$HOME/project-offloads/pool-v3-20261203/toolchain/agave-v4.4.2/bin:$PATH SBF_FLAGS="--skip-tools-install" cap bash build/programs/build-programs-devnet.sh "$W/so-v3" ) > programs-v3.log 2>&1; echo "programs-v3 exit $?"
sha256sum so-v0/*.so so-v3/*.so; ls -l so-v0/*.so so-v3/*.so
echo BUILD1-DONE
