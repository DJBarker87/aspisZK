#!/usr/bin/env bash
# Run from a new, empty build directory. --check verifies the source manifest only.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
[[ -z $(ls -A .) && ( $# == 0 || ( $# == 1 && $1 == --check ) ) ]]
(cd "$v2/xclient" && sha256sum --quiet -c raw.sha256)
mkdir -p client/{src,lib,logs}/AspisV2Client {local,proof}/{src,lib,logs}
echo 'name = "clientproof"' >local/lakefile.toml
cp local/lakefile.toml client/
cp local/lakefile.toml proof/
for m in Types Funs; do
  raw="$v2/xclient/raw/AspisV2Client/$m"
  cp "$raw.lean" client/src/AspisV2Client/
  sed '/^set_option maxRecDepth 4096$/a\
namespace AspisV2Client
' "${raw}External_Template.lean" > "client/src/AspisV2Client/${m}External.lean"
done
prior=$(python3 -B "$here/audit.py" --prior)
for m in $prior; do
  case "$m" in
    Loops) python3 -B "$v2/clientproof/loops.py" > local/src/Loops.lean ;;
    ClientCells) cp "$v2/clientproof/Cells.lean" local/src/ClientCells.lean ;;
    *) cp "$v2/clientproof/$m.lean" local/src/ ;;
  esac
done
cp "$here"/*.lean proof/src/
python3 -B "$here/poseidon.py" > proof/src/RoundProof.lean
python3 -B "$here/packing.py" > proof/src/Packing.lean
python3 -B "$here/writers.py" > proof/src/SplitInput.lean
targets=$(python3 -B "$here/audit.py" --generate)
awk -F '\t' 'NR>1 {split($1,x,"/"); print $6 "  " x[1] "/src/" substr($1,length(x[1])+2) ".lean"}' \
  "$here/runs.tsv" | sha256sum --quiet -c -
if [[ $# == 1 ]]; then echo "Client proof sources match"; exit 0; fi

# Supply the read-only packages from the PIN-5 and COUPLING15 builds.
export PIN5_BASE=$(realpath "${PIN5_BASE:?}")
export MAIN=$(realpath "${MAIN:?}")
deps=$(realpath "${COUPLING15:?}")
: "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"
for base in "$PIN5_BASE" "$MAIN" "$deps/bal" "$deps/join" "$BCHLINK_LIB/.."; do
  [[ ! -e $base/lib/AspisV2Client ]]
  for m in $prior $targets; do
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
(cd proof && bash "$v2/coupling12/run.sh" $targets)
python3 -B "$here/audit.py" "$(tail -1 "$here/runs.tsv" | cut -f7)"
cmp axioms.tsv "$here/axioms.tsv"
