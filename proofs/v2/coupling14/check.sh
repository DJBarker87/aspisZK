#!/usr/bin/env bash
# Use an empty working directory and read-only PIN-5 imports.
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
[[ -z $(ls -A .) && ( $# == 0 || ( $# == 1 && $1 == --check ) ) ]]
export MAIN=$(realpath "${MAIN:?}")
export PIN5_BASE=$(realpath "${PIN5_BASE:?}")
export R3=$(realpath "${R3:?}")
for part in AspisV2 AspisV2Prover AspisV2Pool; do
  expected=$(awk -v p="/raw/$part/Funs.lean" 'index($2,p){print $1}' "$here/../pin18/pin18-raw-lean.sha256")
  [[ $(sha256sum "$MAIN/src/$part/Funs.lean" | cut -d' ' -f1) == "$expected" ]]
  if [[ $part != AspisV2Pool || -e $PIN5_BASE/src/$part/Funs.lean ]]; then
    [[ $(sha256sum "$PIN5_BASE/src/$part/Funs.lean" | cut -d' ' -f1) == "$expected" ]]
  else
    [[ ! -e $PIN5_BASE/lib/$part ]]
  fi
done
(cd "$R3" && sha256sum --quiet -c "$here/../pin8/client.sha256" \
  -c "$here/../coupling13/wire.sha256" -c "$here/../pin5/pin5-prover-sources.sha256")
mkdir src lib logs
echo 'name = "coupling14"' >lakefile.toml
python3 -B "$here/inventory.py"
cmp inventory.tsv "$here/inventory.tsv"
python3 -B "$here/stage.py"
targets=(Driver Seed Parametric Running Cut13 Split13 Stopping Guard12 Accepted14 Layout14
  SettlementLog Writes13 Meter10 Publish13 History11 Order11 Observer13 Campaign11 Projection14
  Prefixes12 WalletRun Cuts12 WalletDriver Journal13 Canonical14 Stop12 Return14 Reserve14
  Worker14 Campaign14 Log14 Adaptive14 Coins14 Birthday RetryLaw Charge Issued LedgerLaw
  Parallel14 Marked14 Client14 Input14 Bridge14)
diff <(printf '%s\n' "${targets[@]}") <(tail -n+2 "$here/runs.tsv" | cut -f1)
awk -F '\t' 'NR>1 {print $6 "  src/" $1 ".lean"}' "$here/runs.tsv" | sha256sum --quiet -c -
if [[ $# == 1 ]]; then exit 0; fi
export IMPORTS="$PIN5_BASE/lib:$MAIN/lib"
bash "$here/../coupling12/run.sh" "${targets[@]}"
python3 -B "$here/audit.py" "${targets[@]}"
cmp axioms.tsv "$here/axioms.tsv"
