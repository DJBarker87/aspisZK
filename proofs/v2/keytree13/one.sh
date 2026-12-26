#!/usr/bin/env bash
# Run from the isolated work directory. Supply paths to the checked caches.
set -euo pipefail
: "${REPLAY:?}" "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"
CONE=$REPLAY/run
base=$REPLAY/pin5_base
test "$(cat "$REPLAY/source-revision.txt")" = 99a3fd1974ded7546480c4af01f661030b7d5a00
[[ ${1:-} =~ ^[A-Za-z][A-Za-z0-9_]*$ ]]
test ! -L lib
export PATH="$LEAN_BIN_DIR:/usr/bin:/bin"
check() { echo "$1  $2" | sha256sum -c --status; }
for dir in "$base" "$CONE/ext10"; do
  check 6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4 "$dir/src/AspisV2/Funs.lean"
  check 16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267 "$dir/src/AspisV2Prover/Funs.lean"
done
check 3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51 "$CONE/main_cone10/src/AspisV2Pool/Funs.lean"
check 83aeeae310a2aec93cdde282f3ee0c0e61c0165247184d70c3e15bef50600bec "$CONE/client/src/AspisV2Client/Funs.lean"
if [[ $1 == Joint ]]; then : "${POOL6:?supply the PIN-6 Pool6 workspace}"; fi
export LEAN_PATH="$PWD/lib"
if [[ -n ${POOL6:-} ]]; then
  check cc3f06a0cdccbe21510b8bcf1f083242a683176107f08cb75c41e2e9fa0205ca "$POOL6/src/AspisV2Wrap4/Funs.lean"
  check 4fe4d7bbff594490873255e57e5014cb42a75b53abd7bdf45a752fda439e6a29 "$POOL6/src/Pool6.lean"
  LEAN_PATH+=":$POOL6/lib"
  for d in join browser retry; do LEAN_PATH+=":$POOL6/$d/lib"; done
fi
for p in keys12 fix11 complete10 expiry6 link10 proof10 proof9 proof8 proof6 proof5 proof4 proof3 proof client local join10 arith10 main_cone10 pin5_vref10 vref10 pin5_above10 bal10 pin5_below10 main_clean10 ext10; do
  LEAN_PATH+=":$CONE/$p/lib"
done
LEAN_PATH+=":$base/lib:$CONE/cone_lib:$BCHLINK_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for d in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH+=":$d"; done
mkdir -p "lib/$(dirname "$1")" logs
test -f lakefile.toml || echo 'name = "wallet13"' > lakefile.toml
name=${1//\//_}
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -o "logs/$name.time" -f '%x\t%e\t%M\t%W' lake env lean -j1 -M7000 -DElab.async=false \
  -R src -o "lib/$1.olean" "src/$1.lean" 2>&1 | tee "logs/$name.log"
cat "logs/$name.time"
