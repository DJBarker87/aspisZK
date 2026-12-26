#!/usr/bin/env bash
# Start from an empty directory. Use COUPLING11 only as a read-only import.
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
[[ -z $(ls -A .) && ( $# == 0 || ( $# == 1 && $1 == --check ) ) ]]
export MAIN=$(realpath "${MAIN:?}")
prover=$(realpath "${PROVER:?}")
for part in AspisV2 AspisV2Prover AspisV2Pool; do
  expected=$(awk -v p="/raw/$part/Funs.lean" 'index($2,p){print $1}' "$here/../pin18/pin18-raw-lean.sha256")
  [[ $(sha256sum "$MAIN/src/$part/Funs.lean" | cut -d' ' -f1) == "$expected" ]]
done
(cd "$MAIN/src" && sha256sum --quiet -c "$here/upstream.sha256")
mkdir -p {balanced,link}/{src,lib,logs}
for p in balanced link; do echo "name = \"$p\"" >"$p/lakefile.toml"; done
(cd balanced && python3 -B "$here/stage.py" >newlist)
cp "$here/Payload12.lean" balanced/src/
echo Payload12 >>balanced/newlist
cmp balanced/upstream.sha256 "$here/upstream.sha256"
cp "$here"/{Rank12,Key12,Prefixes12,Cuts12,Trace12,Game12,Return12}.lean link/src/
printf '%s\n' Rank12 Key12 Prefixes12 Cuts12 Trace12 Game12 Stop12 Return12 >link/newlist
(cd link && python3 -B "$here/stop.py")
python3 -B "$here/builder.py" "$prover" "$MAIN" >routes.tsv
python3 -B "$here/format.py" "$prover" >offsets.tsv
cmp offsets.tsv "$here/offsets.tsv"
cmp routes.tsv "$here/routes.tsv"
awk -F '\t' 'NR>1 {split($1,x,"/");print $6 "  " x[1] "/src/" x[2] ".lean"}' "$here/runs.tsv" | sha256sum --quiet -c -
diff <(for d in balanced link; do sed "s|^|$d/|" "$d/newlist"; done) <(tail -n+2 "$here/runs.tsv"|cut -f1)
if [[ $# == 1 ]]; then exit 0; fi
prior=$(realpath "${ELEVEN:?}")
attempt=$(realpath "${ATTEMPT:?}")
export BASE_LINK="$PWD/balanced/lib:$prior/eleven/lib:$prior/build/work/lib:$attempt/lib:$prior/build/prior/lib:$MAIN/lib:$prior/build/nine/lib"
[[ -f "$prior/eleven/lib/Wallet11.olean" && -f "$prior/eleven/lib/Campaign11.olean" ]]
(cd balanced && bash "$here/run.sh" $(cat newlist))
(cd link && IMPORTS="$BASE_LINK" bash "$here/run.sh" $(cat newlist))
python3 -B "$here/audit.py"
