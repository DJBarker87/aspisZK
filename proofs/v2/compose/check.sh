#!/usr/bin/env bash
# Execute inside an empty build directory. The inputs are read-only.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
base=$(realpath "${PIN5_BASE:?}")
refine=$(realpath "${REFINE9_BASE:?}")
backend=$(realpath "${AENEAS_LEAN:?}")
bch=$(realpath "${BCHLINK_LIB:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
for item in src lib logs lakefile.toml lake-manifest.json .lake; do
  if [[ -e $item || -L $item ]]; then
    echo "Expected a fresh workspace, found $item" >&2
    exit 1
  fi
done
[[ $# == 0 || ( $# == 1 && $1 == --preflight ) ]]
"${scope[@]}" lean --version | grep -F 'version 4.36.0-rc2,'
tar xzf "${STAGE_TAR:?}"
python3 -B "$here/stage_funds10.py" src "${POOL_RAW:?}" "${VERIFIER_RAW:?}"
for tree in src "$base/src" "$refine/src"; do
  (cd "$tree"
   sha256sum --quiet -c - <<'PIN'
6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4  AspisV2/Funs.lean
16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267  AspisV2Prover/Funs.lean
PIN
  )
done
(cd src && sha256sum --quiet -c "$v2/port5b/compiled6.sha256" &&
  sha256sum --quiet -c "$v2/prover-refine5/compiled.sha256")
(cd "$base/src" && sha256sum --quiet -c "$v2/port5b/compiled6.sha256")
(cd "$refine/src" && sha256sum --quiet -c "$here/refine9.sha256")
cmp "$bch/../src/BCHLink/Proximity.lean" "$v2/bchlink/BCHLink/Proximity.lean"
test -f "$bch/BCHLink/Proximity.olean"
cp "$v2/prover7/"*.lean src/
"${scope[@]}" python3 -B "$v2/prover7/fixture.py" src/Withdrawal7.lean
python3 -B "$v2/prover7/checkpoint.py" src
python3 -B "$here/interfaces.py" src
"${scope[@]}" python3 -B "$here/serial.py" src/compose/Serial.lean
python3 -B "$here/receipts.py" --sources
if [[ ${1:-} == --preflight ]]; then exit 0; fi

while read -r hash file; do
  test -f "$refine/lib/${file%.lean}.olean"
done < "$here/refine9.sha256"
mkdir lib logs
printf 'name = "joint5"\n' > lakefile.toml
export LEAN_PATH="$PWD/lib:$refine/lib:$base/lib:$bch:$backend/.lake/build/lib/lean"
for pkg in "$backend"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
while read -r n status wall rss swap sha reports; do
  if [[ $n == module ]]; then continue; fi
  mkdir -p "lib/$(dirname "$n")" "logs/$(dirname "$n")"
  "${scope[@]}" /usr/bin/time -o "logs/$n.time" -f "$n\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -o "lib/$n.olean" "src/$n.lean" \
    >"logs/$n.log" 2>&1 || { head -40 "logs/$n.log"; exit 1; }
  cat "logs/$n.time"
  if grep -Eq 'sorryAx|uses .sorry.|error:|ofReduceBool|trustCompiler' "logs/$n.log"; then
    exit 1
  fi
done < "$here/runs.tsv"
python3 -B "$here/receipts.py"
diff -u "$here/axioms.txt" logs/axioms.txt
