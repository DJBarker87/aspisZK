#!/usr/bin/env bash
# Run inside a fresh stage.py --compiled-only --with-prover5 workspace.
# Pass --sources to check only generated Lean source hashes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
rev=ffee04ee8186e3211f1225e34b6adde19417935b
for item in lib logs lakefile.toml lake-manifest.json .lake src/compose deps.sha256; do
  if [[ -e $item || -L $item ]]; then
    echo "Expected a fresh stage, found $item" >&2
    exit 1
  fi
done
[[ -d src && ! -L src ]] || exit 1
[[ $(shasum -a 256 src.sha256 | cut -d' ' -f1) == adff5ed31d1867267059f1797f53ceec02a01ca7375a4b3aaf37f6e6f438e0ae ]]
(cd src && shasum -a 256 --quiet -c ../src.sha256)
scope=(env)
if [[ ${1:-} != --sources ]]; then
  base=$(realpath "${PIN5_BASE:?}")
  a=$(realpath "${AENEAS_LEAN:?}")
  bch=$(realpath "${BCHLINK_LIB:?}")
  export PATH="${LEAN_BIN_DIR:?}:$PATH"
  export LEAN_PATH="$PWD/lib:$base/lib:$bch:$a/.lake/build/lib/lean"
  for pkg in "$a"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$pkg"
  done
  (cd "$base/src" && sha256sum --quiet -c "$v2/port5b/compiled6.sha256")
  scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
  "${scope[@]}" lean --version | grep -F 'version 4.36.0-rc2,'
fi
mkdir src/compose
if [[ -n ${COMPOSE_PROVER:-} ]]; then
  cp "$COMPOSE_PROVER" src/compose/Prover.lean
else
  git -C "$v2" show "$rev:docs/v2-128/compose/Prover.lean" >src/compose/Prover.lean
fi
awk 'NR==1 {next} $1=="compose/Prover" {exit} {print $6 "  " $1 ".lean"}' "$here/runs.tsv" >deps.sha256
for name in Noise7 Evaluation7 Contracts7 Retry7 Recovered7 Seeds7 End7; do
  cp "$v2/prover7/$name.lean" src/
done
cp "$here"/*.lean src/
for flag in '' '--check'; do
  "${scope[@]}" python3 -B "$v2/prover7/fixture.py" src/Withdrawal7.lean ${flag:+"$flag"}
  python3 -B "$v2/prover7/checkpoint.py" src ${flag:+"$flag"}
  for pair in encoding:Encoding record:Record inputs:Inputs fill:Fill balance:Balance \
      receipt:Receipt terminal:Horner suffix:Suffix pair:Pair log:Log wire:Wire replay:Core; do
    python3 -B "$here/${pair%:*}.py" "src/${pair#*:}8.lean" ${flag:+"$flag"}
  done
done
(cd src && awk 'NR>1 {print $6 "  " $1 ".lean"}' "$here/runs.tsv" | shasum -a 256 --quiet -c -)
if [[ ${1:-} == --sources ]]; then exit 0; fi
mkdir -p lib/compose logs/compose
printf 'name = "prover8"\n' >lakefile.toml
while read -r name status wall rss swap sha; do
  if [[ $name == module ]]; then continue; fi
  "${scope[@]}" /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -o "lib/$name.olean" "src/$name.lean" \
    >"logs/$name.log" 2>&1 || { tail -40 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
  if grep -E 'sorryAx|uses .sorry.|: error|Lean.ofReduceBool|Lean.trustCompiler' "logs/$name.log"; then exit 1; fi
done < "$here/runs.tsv"
python3 -B "$here/receipts.py"
diff -u "$here/axioms.tsv" logs/axioms.tsv
