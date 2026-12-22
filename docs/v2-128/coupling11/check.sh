#!/usr/bin/env bash
# Run in a new empty directory on the build host with the PIN-5 package roots.
set -euo pipefail
unset PYTHONOPTIMIZE
v2=$(cd "$(dirname "$0")/.." && pwd)
here="$v2/coupling11"
[[ -z "$(ls -A .)" ]]
[[ $# == 0 || ( $# == 1 && $1 == --check ) ]]
MAIN=$(realpath "${MAIN:?}")
ATTEMPT=$(realpath "${ATTEMPT:?}")
THREE=$(realpath "${THREE:?}")
export MAIN ATTEMPT THREE
[[ -d "$THREE/src" && -d "$MAIN/lib" && -d "$ATTEMPT/lib" ]]
mkdir build eleven eleven/{lib,logs,src}
export TEN=$PWD/build
(cd build && bash "$v2/coupling10/check.sh" --check)
printf 'name = "eleven"\n' >eleven/lakefile.toml
(cd eleven && python3 -B "$here/stage.py" >modules && python3 -B "$here/balanced.py")
cp build/nine/src/{Mass9,Composition9,Wallet9}.lean build/work/src/{Visits10,Fold10,Replay10,Branch10,Compose10}.lean eleven/src/
cp "$here/"*.lean eleven/src/
python3 -B "$here/sites.py" >sites.tsv
cmp "$here/sites.tsv" sites.tsv
awk -F '\t' 'NR>1 {split($1,p,"/");print $6 "  " (p[1]=="eleven"?"":"build/") p[1] "/src/" p[2] ".lean"}' "$here/runs.tsv" | sha256sum -c -
if [[ $# == 0 ]]; then
  export PATH="${LEAN_BIN_DIR:?}:$PATH"
  base="${BCHLINK_LIB:?}:${AENEAS_LEAN:?}/.lake/build/lib/lean"
  for pkg in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do base="$base:$pkg"; done
  export LEAN_PATH="$TEN/work/lib:$TEN/nine/lib:$ATTEMPT/lib:$TEN/prior/lib:$MAIN/lib:$base"
fi
compile_group() (
  package=${1#build/}
  cd "$1"
  shift
  for name in "$@"; do
    file="src/$name.lean"
    sha=$(sha256sum "$file" | cut -d' ' -f1)
    printf '%s/%s\n' "$package" "$name" >>"$TEN/targets"
    if [[ $mode == check ]]; then continue; fi
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
      lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$name.olean" "$file" \
      >"logs/$name.log" 2>&1 || { head -45 "logs/$name.log"; exit 1; }
    cat "logs/$name.time"
    if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$name.log"; then exit 1; fi
  done
)
mode=build
if [[ $# == 1 ]]; then mode=check; fi
compile_group build/prior Birthday RetryLaw WalletRun WalletDriver Capacity ReservationGap CampaignWallet \
  DuplicateGap Prefix Issued LedgerLaw Charge Monitor7 MaskRoute MaskOrder FieldOrder FieldValues \
  Witness7 Lower7 Logged SettlementLog Log7 Clock7 Publish7 Replay7 RankOrder Rank8 Branch7 Failure7 Live7 Guard8
compile_group build/nine Rank9
compile_group build/prior Both8 CounterBridge NoiseWitness Draw7 Context7 Lists8 Trees8 Payment8 Builder8
compile_group build/nine Wallet9
compile_group build/prior Settlement7 Source7
compile_group build/nine Bridge9 Joint9 Cut9 Words9 Scan9 Encode8 Calls8 Schedule8 Events8 Used9 Last9 \
  Decide9 Gap9 Mass9 Interleave9 Composition9
compile_group build/work Meter10 Count10 Scan10 Mixed10 Visits10 Bits10 Prepare10 \
  Fold10 Replay10 Branch10 Compose10
# The prover Bridge9 now takes precedence. The client uses PaymentBridge11.
if [[ $mode == build ]]; then export LEAN_PATH="$PWD/eleven/lib:$TEN/work/lib:$ATTEMPT/lib:$TEN/prior/lib:$MAIN/lib:$TEN/nine/lib:$base"; fi
read -ra modules <eleven/modules
compile_group eleven "${modules[@]}"
compile_group eleven Both8 Lists8 Trees8 Payment8 Builder8 PaymentBridge11 Fields11 Execution11 \
  Wallet9 Gap9 Mass9 Composition9 Visits10 Fold10 Replay10 Branch10 Compose10 \
  Balanced11 Reports11 Decision11 History11 Order11 Transfer11 Publication11 Wallet11 Campaign11
diff <(sort "$TEN/targets") <(awk 'NR>1 {print $1}' "$here/runs.tsv" | sort)
if [[ $mode == build ]]; then python3 -B "$here/audit.py"; fi
