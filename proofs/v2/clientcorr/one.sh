#!/usr/bin/env bash
# Run in a fresh working directory. The REDO6 cache is read only.
set -euo pipefail
: "${REPLAY:?}" "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"
r=$REPLAY/run
test "$(cat "$REPLAY/source-revision.txt")" = 99a3fd1974ded7546480c4af01f661030b7d5a00
(cd "$r" && sha256sum -c --quiet - <<'HASHES'
6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4  ext10/src/AspisV2/Funs.lean
16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267  ext10/src/AspisV2Prover/Funs.lean
3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51  main_cone10/src/AspisV2Pool/Funs.lean
83aeeae310a2aec93cdde282f3ee0c0e61c0165247184d70c3e15bef50600bec  client/src/AspisV2Client/Funs.lean
97e395c1cc85b499db4f1be3c256bda519aae2431445e07a577c0b29920e205a  join10/src/Driver.lean
7775c2ba84695dc97585702962da6aea5d04e91dc731ef6dabb83ee22e84186d  keys12/src/keysproof/KeyTreeModel.lean
c9e4dd2cb80a16386dafa238d66fe974118517b666e99ba1e98813255db26a99  keys12/src/keysproof/KeyTreePrf.lean
6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4  ../pin5_base/src/AspisV2/Funs.lean
16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267  ../pin5_base/src/AspisV2Prover/Funs.lean
6aad592e839c58829bc4edcf0f8280aed500017589b0770a4efcb679dff0db09  local/src/Digest.lean
HASHES
)
m=${1:?module}
[[ $m =~ ^[A-Za-z0-9_]+$ ]]
test ! -L lib
mkdir -p lib logs
export PATH="$LEAN_BIN_DIR:$PATH"
lp="$PWD/lib"
for d in keys12 fix11 complete10 expiry6 link10 proof10 proof9 proof8 proof6 proof5 proof4 proof3 proof local client ext10; do
  lp="$lp:$r/$d/lib"
done
lp="$lp:$r/cone_lib:$REPLAY/pin5_base/lib:$BCHLINK_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for d in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  if test -d "$d"; then lp="$lp:$d"; fi
done
name=${m##*/}
sha=$(sha256sum "src/$m.lean" | cut -d' ' -f1)
printf 'name = "correspondence"\n' > lakefile.toml
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "$m\t%x\t%e\t%M\t%W\t$sha" -o "logs/$name.time" \
  env LEAN_PATH="$lp" lake env lean -j1 -M7000 -DElab.async=false -R src \
    -o "lib/$m.olean" "src/$m.lean" >"logs/$name.log" 2>&1 || {
    cat "logs/$name.time"; head -60 "logs/$name.log"; exit 1; }
cat "logs/$name.time"
if grep -E 'sorryAx|uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler|: error:' "logs/$name.log"; then exit 1; fi
