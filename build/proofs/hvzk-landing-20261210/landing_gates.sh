#!/usr/bin/env bash
# Fresh-tree gates for the HVZK landing (10 December 2026), run on the build host from a git archive of the landing commit.
# Modelled on build/proofs/release-20261208/landing_gates.sh as run for the pin of 9 December 2026.
# usage: landing_gates.sh <lane a|b> <tree tarball> <work dir>
# Lane a: 1 programs  build/programs/build-programs.sh (v0; hashes of record: verifier 47b183cd..., the HVZK build,
#                     Pool 7066b088..., Registry 5e128d77..., upload 9b2ab3d4...) and build-programs-devnet.sh
#                     (sBPFv3 Pool 31ad377c..., unchanged by HVZK)
#         2 emissions build/proofs/emission/run_all.sh (verifier, pool, client-quick) compared with the published packages,
#                     and the page wrapper by its emit.sh
# Lane b: 3 page      build/page/build-page.sh at its fixed path, twice (wasm c1aaff1a..., per HVZK-PIN-STEP1)
#         4 tests     cargo test --workspace --release --locked --no-run; then the workspace run (--no-fail-fast, failures
#                     compared with the 11 known on main), the program adapter tests (57 known), and the HVZK tests:
#                     mute_tests (prover release-quick), the pole tests (prover full-check), r10_semantic_cut (degree 18)
# Each step runs in its own capped scope (MemoryHigh 6G, MemoryMax 8G, swap 0); cargo -j from CARGO_BUILD_JOBS (4).
set -uo pipefail
LANE=${1:?lane}; TGZ=${2:?tarball}; W=${3:?work dir}
mkdir -p "$W"; cd "$W"; rm -rf src; mkdir src; tar -xzf "$TGZ" -C src
export OFFLOADS=$HOME/project-offloads CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-4} RUST_MIN_STACK=67108864 PATH=$HOME/.cargo/bin:$HOME/.local/share/solana/install/releases/3.1.13/solana-release/bin:$HOME/project-offloads/wasm-probe-20261123/tools/bin:$PATH
cap() { systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0 /usr/bin/time -v "$@"; }
fail=0; res() { echo "$1 $2"; [ "$2" = PASS ] || fail=1; }
if [ "$LANE" = a ]; then
( cd src && cap bash build/programs/build-programs.sh "$W/so-v0" ) > programs-v0.log 2>&1 && res programs-v0 PASS || res programs-v0 FAIL
( cd src && PATH=$HOME/project-offloads/pool-v3-20261203/toolchain/agave-v4.4.2/bin:$PATH cap bash build/programs/build-programs-devnet.sh "$W/so-v3" ) > programs-v3.log 2>&1 && res pool-v3 PASS || res pool-v3 FAIL
sha256sum so-v0/*.so so-v3/*.so > programs.sha256
( cd src/build/proofs/emission && ASPIS_TOOLS_BIN=${ASPIS_TOOLS_BIN:?tools bin} ASPIS_TOOL_HASHES=${ASPIS_TOOL_HASHES:-record} cap bash run_all.sh "$W/src" "$W/emit" ) > emit.log 2>&1
rm -rf pub; mkdir -p pub; cp -r src/build/proofs/frozen-pin/pin/packages/{verifier,client-quick} pub/
mkdir -p pub/pool; cp src/proofs/extracted/pool-v2-notes/SHA256SUMS pub/pool/SHA256SUMS
python3 src/build/proofs/emission/compare.py emit/packages pub > compare.log 2>&1 && res emissions PASS || res emissions FAIL
( cd src && SRC_DIR="$W/src" OUT_DIR="$W/wrapd" cap bash build/proofs/emission/page-wrapper/emit.sh ) > wrapd.log 2>&1
ok=1; n=0; for f in wrapd/raw/WrapD/*.lean; do n=$((n+1)); cmp -s "$f" "src/proofs/extracted/page-wrapper/WrapD/$(basename "$f")" || { ok=0; echo "DIFF $(basename "$f")"; }; done > wrapd.diff
[ $ok = 1 ] && [ $n -ge 4 ] && res page-wrapper PASS || res page-wrapper FAIL
else
WASM=c1aaff1a1d560827a295365432709b98fcc5374dd16554af9982079106e3d916
( cd src && git init -q && git add -A && git -c user.name=gate -c user.email=gate@localhost commit -qm gate && cap bash build/page/build-page.sh ) > page.log 2>&1
grep -q $WASM page.log && res page-wasm PASS || res page-wasm FAIL
( cd src && cap bash build/page/build-page.sh ) > page2.log 2>&1
grep -q $WASM page2.log && res page-determinism PASS || res page-determinism FAIL
( cd src && cap cargo test --workspace --release --locked --no-run ) > tests.log 2>&1 && res tests-compile PASS || res tests-compile FAIL
( cd src && cap cargo test --workspace --release --locked --no-fail-fast -- --test-threads=4 ) > tests-run.log 2>&1; echo "workspace-run exit $?"
( cd src && ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q cap cargo test -p aspis-r1-cost-probe-program --release --locked --features "aspis,no-entrypoint" -- --test-threads=1 ) > tests-adapter.log 2>&1; echo "adapter-run exit $?"
( cd src && cap cargo test -p aspis-r1-cost-probe --release --locked --features "prover release-quick" --lib mute_tests -- --test-threads=4 ) > tests-mute.log 2>&1 && res mute-tests PASS || res mute-tests FAIL
( cd src && cap cargo test -p aspis-r1-cost-probe --release --locked --features "prover full-check" --lib pole -- --test-threads=4 ) > tests-pole.log 2>&1 && res pole-tests PASS || res pole-tests FAIL
( cd src && cap cargo test -p aspis-prover --release --locked --features insecure-spend-fixture --test r10_semantic_cut -- --test-threads=4 ) > tests-r10.log 2>&1 && res r10-semantic-cut PASS || res r10-semantic-cut FAIL
fi
echo "exit $fail"; exit $fail
