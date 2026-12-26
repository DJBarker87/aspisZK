#!/usr/bin/env bash
# Start in a new empty directory with MAIN and ATTEMPT on the same PIN-5.
set -euo pipefail
unset PYTHONOPTIMIZE
v2=$(cd "$(dirname "$0")/.." && pwd)
[[ -z "$(ls -A .)" ]]
[[ $# == 0 || ( $# == 1 && $1 == --check ) ]]
export PIN5_BASE=$(realpath "${MAIN:?}")
attempt=$(realpath "${ATTEMPT:?}")
[[ -d "$PIN5_BASE/lib" && -d "$attempt/lib" && "$attempt" != "$PIN5_BASE" ]]
(cd "$PIN5_BASE/src" && grep '/Funs.lean$' "$v2/pin18/pin18-raw-lean.sha256" | sed -E 's#  [^/]+/raw/#  #' | sha256sum -c -)
for dir in prior nine work; do
  mkdir "$dir" "$dir"/{lib,logs,src}
  printf 'name = "%s"\n' "$dir" >"$dir/lakefile.toml"
done
(cd prior && python3 -B "$v2/coupling8/stage.py")
(cd nine && python3 -B "$v2/coupling9/stage.py")
(cd work && python3 -B "$v2/coupling10/stage.py")
sed 's/^import Join$/import Distance/' "$v2/coupling/Logged.lean" >prior/src/Logged.lean
sed 's/^import Derivation$/import FieldValues/' "$v2/coupling/CounterBridge.lean" >prior/src/CounterBridge.lean
cp "$v2/coupling7/ComposeCoupled.lean" prior/src/Source7.lean
cp "$v2/coupling9/ComposeCoupled.lean" nine/src/Composition9.lean
cp "$v2/coupling9/"*.lean nine/src/
cp "$v2/coupling10/"*.lean work/src/
while read -r name; do
  [[ -f "prior/src/$name.lean" ]] && continue
  cp "$v2"/coupling[2-8]/"$name.lean" prior/src/
done < <(sed -n 's#^prior/\([[:alnum:]]*\)[[:space:]].*#\1#p' "$v2/coupling10/runs.tsv")
awk -F '\t' 'NR>1 {split($1,p,"/");print $6 "  " p[1] "/src/" p[2] ".lean"}' "$v2/coupling10/runs.tsv" | sha256sum -c -
if [[ $# == 1 ]]; then exit 0; fi
export PATH="${LEAN_BIN_DIR:?}:$PATH"
export LEAN_PATH="$PWD/work/lib:$PWD/nine/lib:$attempt/lib:$PWD/prior/lib:$PIN5_BASE/lib:${BCHLINK_LIB:?}:${AENEAS_LEAN:?}/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
compile_group() (
  cd "$1"
  shift
  for name in "$@"; do
    file="src/$name.lean"
    sha=$(sha256sum "$file" | cut -d' ' -f1)
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
      lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$name.olean" "$file" \
      >"logs/$name.log" 2>&1 || { head -45 "logs/$name.log"; exit 1; }
    cat "logs/$name.time"
    if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$name.log"; then exit 1; fi
  done
)
compile_group prior Birthday RetryLaw WalletRun WalletDriver Capacity ReservationGap CampaignWallet \
  DuplicateGap Prefix Issued LedgerLaw Charge Monitor7 MaskRoute MaskOrder FieldOrder FieldValues \
  Witness7 Lower7 Logged SettlementLog Log7 Clock7 Publish7 Replay7 RankOrder Rank8 Branch7 Failure7 Live7 Guard8
compile_group nine Rank9
compile_group prior Both8 CounterBridge NoiseWitness Draw7 Context7 Lists8 Trees8 Payment8 Builder8
compile_group nine Wallet9
compile_group prior Settlement7 Source7
compile_group nine Bridge9 Joint9 Cut9 Words9 Scan9 Encode8 Calls8 Schedule8 Events8 Used9 Last9 \
  Decide9 Gap9 Mass9 Interleave9 Composition9
compile_group work Meter10 Pool10 Joint10 Joined10 Count10 Scan10 Mixed10 Visits10 Bits10 Prepare10 \
  Fold10 Replay10 Branch10 Compose10
python3 -B "$v2/coupling10/audit.py"
