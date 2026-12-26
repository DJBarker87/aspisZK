#!/usr/bin/env bash
# Use an empty working directory and read-only PIN-5 imports.
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
[[ -z $(ls -A .) && ( $# == 0 || ( $# == 1 && $1 == --check ) ) ]]
export MAIN=$(realpath "${MAIN:?}")
export PIN5_BASE=$(realpath "${PIN5_BASE:?}")
for part in AspisV2 AspisV2Prover AspisV2Pool; do
  expected=$(awk -v p="/raw/$part/Funs.lean" 'index($2,p){print $1}' "$here/../pin18/pin18-raw-lean.sha256")
  [[ $(sha256sum "$MAIN/src/$part/Funs.lean" | cut -d' ' -f1) == "$expected" ]]
  if [[ $part != AspisV2Pool || -e $PIN5_BASE/src/$part/Funs.lean ]]; then
    [[ $(sha256sum "$PIN5_BASE/src/$part/Funs.lean" | cut -d' ' -f1) == "$expected" ]]
  else
    [[ ! -e $PIN5_BASE/lib/$part ]]
  fi
done
(cd "$MAIN/src" && sha256sum --quiet -c "$here/../coupling12/upstream.sha256")
mkdir -p {bal,join}/{src,lib,logs}
echo 'name = "balanced"' >bal/lakefile.toml
echo 'name = "wallet"' >join/lakefile.toml
(cd bal && python3 -B "$here/../coupling12/stage.py" >targets)
cmp bal/upstream.sha256 "$here/../coupling12/upstream.sha256"
(
  cd join
  echo Domain15 >targets
  python3 -B "$here/join.py" >>targets
  for script in split paths sites gate; do python3 -B "$here/$script.py"; done
  cp "$here"/*.lean src/
  modules=(Compare15 Materials15 Builder15 Bytes15 Paths15 NodeSplit15 Slot15
    Prefix15 Reverse15 Seeded15 Sites15 Pool15 Journal15 Correspondence15
    Client15 Hooks15 Campaign15 Spend15 Outer15 Gate15 GateSplit15 Ranks15
    Decision15 Bound15)
  printf '%s\n' "${modules[@]}" >>targets
)
diff <(for d in bal join; do sed "s|^|$d/|" "$d/targets"; done) <(tail -n+2 "$here/runs.tsv"|cut -f1)
awk -F '\t' 'NR>1 {split($1,x,"/");print $6 "  " x[1] "/src/" x[2] ".lean"}' "$here/runs.tsv" | sha256sum --quiet -c -
if [[ $# == 1 ]]; then exit 0; fi
export IMPORTS="$PIN5_BASE/lib:$MAIN/lib"
(cd bal && bash "$here/../coupling12/run.sh" $(cat targets))
export IMPORTS="$PWD/bal/lib:$IMPORTS"
(cd join && bash "$here/../coupling12/run.sh" $(cat targets))
python3 -B "$here/audit.py"
cmp axioms.tsv "$here/axioms.tsv"
