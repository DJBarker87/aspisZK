#!/usr/bin/env bash
# Run in an empty directory with the read-only PIN-5 packages on the build host.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
[[ -z $(ls -A .) && ( $# == 0 || ( $# == 1 && $1 == --check ) ) ]]
export PIN5_BASE=$(realpath "${PIN5_BASE:?}")
bash "$v2/clientproof3/check.sh" --check
mkdir -p proof4/{src,lib,logs}
cp proof3/lakefile.toml proof4/
cp "$here"/*.lean proof4/src/
python3 -B "$here/public.py" proof4/src
for job in request:ClientRequest balance:ClientRetention commitments:ClientCommitments \
    buffers:ClientBuffers leaves:ClientLeafHash ranges:ClientRanges resume:ClientResume; do
  python3 -B "$here/${job%:*}.py" >"proof4/src/${job#*:}.lean"
done
python3 -B "$here/tasks.py" proof4/src >proof4/src/ClientTasks.lean
targets=$(python3 -B "$here/audit.py" --generate)
awk -F '\t' 'NR>1 {split($1,x,"/"); print $6 "  " x[1] "/src/" substr($1,length(x[1])+2) ".lean"}' \
  "$here/runs.tsv" | sha256sum --quiet -c -
if [[ $# == 1 ]]; then echo "Client proof 4 sources match"; exit 0; fi

prior=$(python3 -B "$v2/clientproof2/audit.py" --prior)
second=$(awk -F '[/\t]' '$1=="proof" && $2!="AuditClientTwo"{print $2}' "$v2/clientproof2/runs.tsv")
third=$(awk -F '[/\t]' '$1=="proof3" && $2!="AuditClientThree"{print $2}' "$v2/clientproof3/runs.tsv")
export MAIN=$(realpath "${MAIN:?}")
deps=$(realpath "${COUPLING15:?}")
: "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"
for base in "$PIN5_BASE" "$MAIN" "$deps/bal" "$deps/join" "$BCHLINK_LIB/.."; do
  [[ ! -e $base/lib/AspisV2Client ]]
  for m in $prior $second $third $targets; do
    if [[ -e $base/lib/$m.olean ]]; then
      echo "Module name collision for $m" >&2
      exit 1
    fi
  done
  for part in AspisV2 AspisV2Prover AspisV2Pool; do
    if [[ -e $base/lib/$part || -e $base/src/$part ]]; then
      for m in Funs Types; do
        sha=$(awk -v p="/raw/$part/$m.lean" 'index($2,p){print $1}' "$v2/pin18/pin18-raw-lean.sha256")
        echo "$sha  $base/src/$part/$m.lean" | sha256sum --quiet -c -
      done
    fi
  done
done
(cd "$deps" && awk -F '\t' 'NR>1{split($1,x,"/");print $6 "  " x[1] "/src/" x[2] ".lean"}' \
  "$v2/coupling15/runs.tsv" | sha256sum --quiet -c -)
[[ -f "$deps/join/lib/Bound15.olean" && -f "$deps/bal/lib/Model12.olean" ]]
[[ -f "$deps/join/lib/Client15.olean" ]]
export IMPORTS="$PIN5_BASE/lib"
(cd client && bash "$v2/coupling12/run.sh" AspisV2Client/{TypesExternal,Types,FunsExternal,Funs})
export IMPORTS="$PWD/client/lib:$deps/join/lib:$deps/bal/lib:$PIN5_BASE/lib:$MAIN/lib"
(cd local && bash "$v2/coupling12/run.sh" $prior)
export IMPORTS="$PWD/local/lib:$IMPORTS"
(cd proof && bash "$v2/coupling12/run.sh" $second)
export IMPORTS="$PWD/proof/lib:$IMPORTS"
(cd proof3 && bash "$v2/coupling12/run.sh" $third)
export IMPORTS="$PWD/proof3/lib:$IMPORTS"
(cd proof4 && bash "$v2/coupling12/run.sh" $targets)
python3 -B "$here/audit.py" "$(tail -1 "$here/runs.tsv" | cut -f7)"
cmp axioms.tsv "$here/axioms.tsv"
