#!/usr/bin/env bash
# Start in a new empty directory. MAIN contains the pinned sources and imports.
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
[[ -z $(ls -A .) && ( $# == 0 || ( $# == 1 && $1 == --check ) ) ]]
export MAIN=$(realpath "${MAIN:?}")
r3=$(realpath "${R3:?}")
for part in AspisV2 AspisV2Prover AspisV2Pool; do
  expected=$(awk -v p="/raw/$part/Funs.lean" 'index($2,p){print $1}' "$here/../pin18/pin18-raw-lean.sha256")
  [[ $(sha256sum "$MAIN/src/$part/Funs.lean" | cut -d' ' -f1) == "$expected" ]]
done
(cd "$r3" && sha256sum --quiet -c "$here/../pin8/client.sha256" -c "$here/wire.sha256" -c "$here/../pin5/pin5-prover-sources.sha256")
mkdir src lib logs
echo 'name = "coupling13"' >lakefile.toml
cp "$here"/../coupling10/Meter10.lean "$here"/../coupling11/{History11,Order11,Campaign11}.lean \
  "$here"/../coupling12/{Prefixes12,Cuts12}.lean "$here"/*.lean src/
python3 -B "$here/stage.py"
python3 -B "$here/constants.py" "$r3" "$MAIN"
python3 -B "$here/../coupling12/builder.py" "$r3" "$MAIN" >routes.tsv
cmp routes.tsv "$here/../coupling12/routes.tsv"
targets=(Meter10 History11 Order11 Campaign11 Prefixes12 Cuts12 Journal13 Cells13 Cut13 Split13 Writes13 Publish13 Observer13)
diff <(printf '%s\n' "${targets[@]}") <(tail -n+2 "$here/runs.tsv"|cut -f1)
awk -F '\t' 'NR>1 {print $6 "  src/" $1 ".lean"}' "$here/runs.tsv" | sha256sum --quiet -c -
if [[ $# == 1 ]]; then exit 0; fi
export IMPORTS="$MAIN-coupling3/lib:$MAIN-coupling/lib:$MAIN/lib"
bash "$here/../coupling12/run.sh" "${targets[@]}"
python3 -B "$here/audit.py" "${targets[@]}"
cmp axioms.tsv "$here/axioms.tsv"
