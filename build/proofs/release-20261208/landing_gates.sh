#!/usr/bin/env bash
# Fresh-clone gates for the one landing (release + notes), run on the build host from a git archive of the landing commit.
# usage: landing_gates.sh <commit> <tree tarball> <work dir>
# Gates (each prints PASS or FAIL; exit 1 if any FAIL):
#   1 programs: build/programs/build-programs.sh (v0, the hashes of record) and build-programs-devnet.sh (the v3 Pool
#     daae4b10...), from the tree
#   2 emissions: build/proofs/emission/run_all.sh (verifier, pool, client-quick; default retired 8 Dec 2026) compared with the
#     published records (pool against proofs/extracted/pool-v2-notes), and the page wrapper by its emit.sh
#   3 page: build/page/build-page.sh at the fixed path; wasm must be c969b643... (the deployed page)
#   4 tests: cargo test --workspace --release --locked --no-run
# Quiet rules: cargo -j from CARGO_BUILD_JOBS (default 4); each step in a capped scope.
set -uo pipefail
C=${1:?commit}; TGZ=${2:?tarball}; W=${3:?work dir}
mkdir -p "$W"; cd "$W"; rm -rf src; mkdir src; tar -xzf "$TGZ" -C src
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-4} PATH=$HOME/.cargo/bin:$HOME/.local/share/solana/install/releases/3.1.13/solana-release/bin:$HOME/project-offloads/wasm-probe-20261123/tools/bin:$PATH OFFLOADS=$HOME/project-offloads
cap() { systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0 "$@"; }
fail=0; res() { echo "$1 $2"; [ "$2" = PASS ] || fail=1; }
# 1 programs
( cd src && cap bash build/programs/build-programs.sh "$W/so-v0" ) > programs-v0.log 2>&1 && res programs-v0 PASS || res programs-v0 FAIL
( cd src && PATH=$HOME/project-offloads/pool-v3-20261203/toolchain/agave-v4.4.2/bin:$PATH cap bash build/programs/build-programs-devnet.sh "$W/so-v3" ) > programs-v3.log 2>&1
[ "$(sha256sum so-v3/aspis_pool.so 2>/dev/null | cut -d' ' -f1)" = daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085 ] && res pool-v3 PASS || res pool-v3 FAIL
# 2 emissions (run_all.sh with the binaries of record; see build/proofs/emission/README.md)
( cd src/build/proofs/emission && ASPIS_TOOLS_BIN=${ASPIS_TOOLS_BIN:?tools bin} ASPIS_TOOL_HASHES=${ASPIS_TOOL_HASHES:-record} cap bash run_all.sh "$W/src" "$W/emit" ) > emit.log 2>&1
rm -rf pub; mkdir -p pub; cp -r src/build/proofs/frozen-pin/pin/packages/{verifier,client-quick} pub/
mkdir -p pub/pool; cp src/proofs/extracted/pool-v2-notes/SHA256SUMS pub/pool/SHA256SUMS
python3 src/build/proofs/emission/compare.py emit/packages pub > compare.log 2>&1 && res emissions PASS || res emissions FAIL
( cd src && SRC_DIR="$W/src" OUT_DIR="$W/wrapd" cap bash build/proofs/emission/page-wrapper/emit.sh ) > wrapd.log 2>&1
# the recipe emits Types, Funs and the two *_Template files; FunsExternal/TypesExternal are hand-wired
ok=1; n=0; for f in wrapd/raw/WrapD/*.lean; do n=$((n+1)); cmp -s "$f" "src/proofs/extracted/page-wrapper/WrapD/$(basename "$f")" || { ok=0; echo "DIFF $(basename "$f")"; }; done > wrapd.diff
[ $ok = 1 ] && [ $n -ge 4 ] && res page-wrapper PASS || res page-wrapper FAIL
# 3 page
( cd src && git init -q && git add -A && git -c user.name=gate -c user.email=gate@localhost commit -qm gate && cap bash build/page/build-page.sh ) > page.log 2>&1
grep -q c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3 page.log && res page-wasm PASS || res page-wasm FAIL
# 4 tests compile
( cd src && cap cargo test --workspace --release --locked --no-run ) > tests.log 2>&1 && res tests-compile PASS || res tests-compile FAIL
exit $fail
