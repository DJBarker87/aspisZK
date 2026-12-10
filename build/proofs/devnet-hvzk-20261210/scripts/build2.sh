#!/usr/bin/env bash
# devnet-hvzk build 2 on e4dd9c58366: programs (both scripts must pass), relayer + setup_sol (release-quick), page wasm at the fixed path
set -uo pipefail
W=$HOME/project-offloads/devhvzk-20261210; TGZ=${1:?tgz}; cd "$W"
rm -rf src so-v0 so-v3; mkdir src; tar -xzf "$TGZ" -C src
export CARGO_BUILD_JOBS=4 PATH=$HOME/.cargo/bin:$HOME/.local/share/solana/install/releases/3.1.13/solana-release/bin:$HOME/project-offloads/wasm-probe-20261123/tools/bin:$PATH
cap() { systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0 /usr/bin/time -v "$@"; }
( cd src && cap bash build/programs/build-programs.sh "$W/so-v0" ) > programs-v0.log 2>&1; echo "programs-v0 exit $?"
( cd src && PATH=$HOME/project-offloads/pool-v3-20261203/toolchain/agave-v4.4.2/bin:$PATH SBF_FLAGS="--skip-tools-install" cap bash build/programs/build-programs-devnet.sh "$W/so-v3" ) > programs-v3.log 2>&1; echo "programs-v3 exit $?"
( cd src && CARGO_TARGET_DIR=$W/target-native cap cargo +1.94.1 build --release --locked --offline -j4 --manifest-path crates/aspis-wallet/Cargo.toml --features release-quick --bin relayer --bin setup_sol ) > native.log 2>&1; echo "native exit $?"
mkdir -p out/bin; cp target-native/release/relayer target-native/release/setup_sol out/bin/; cp src/demo-solflare-browser/devnet/demo_server.py out/bin/
( cd src && git init -q && git add -A && git -c user.name=gate -c user.email=gate@localhost commit -qm gate && cap bash build/page/build-page.sh ) > page.log 2>&1; echo "page exit $?"
rm -rf out/web; cp -a src/demo-solflare-browser/web out/web; rm -rf out/web/pkg; cp -a /var/tmp/aspis-page-build/pkg out/web/pkg
sha256sum so-v0/*.so so-v3/*.so out/bin/* out/web/pkg/* out/web/*.js
echo BUILD2-DONE
