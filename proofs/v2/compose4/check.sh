#!/usr/bin/env bash
# Run in an empty directory after the repository pin check and source staging.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
base=$(realpath "${PIN5_BASE:?}")
ref=$(realpath "${REFINE9_BASE:?}")
backend=$(realpath "${AENEAS_LEAN:?}")
bch=$(realpath "${BCHLINK_LIB:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
[[ $# == 0 || ( $# == 1 && $1 == --preflight ) ]]
for item in src lib logs .lake lakefile.toml lake-manifest.json; do
  [[ ! -e $item && ! -L $item ]] || { echo "Expected a fresh directory, found $item" >&2; exit 1; }
done
tar xzf "${STAGE_TAR:?}"
for tree in src "$base/src"; do
  (cd "$tree" && sha256sum --quiet -c "$v2/port5b/compiled6.sha256")
done
(cd src && sha256sum --quiet -c "$v2/prover-refine5/compiled.sha256")
# Use a verifier cache compiled against this exact base. Cache directories
# containing translations must have identical source files for them.
for pkg in AspisV2 AspisV2Prover; do
  if [[ -f $ref/src/$pkg/Funs.lean || -e $ref/lib/$pkg/Funs.olean ]]; then
    cmp "src/$pkg/Funs.lean" "$ref/src/$pkg/Funs.lean"
  fi
done
(cd "$ref/src" && sha256sum --quiet -c "$v2/compose/refine9.sha256")
cmp "$bch/../src/BCHLink/Proximity.lean" "$v2/bchlink/BCHLink/Proximity.lean"
python3 -B "$v2/compose/stage_funds10.py" src "${POOL_RAW:?}" "${VERIFIER_RAW:?}"
cp "$v2/prover7/"*.lean src/
"${scope[@]}" python3 -B "$v2/prover7/fixture.py" src/Withdrawal7.lean
python3 -B "$v2/prover7/checkpoint.py" src
python3 -B "$v2/compose/interfaces.py" src
"${scope[@]}" python3 -B "$v2/compose/serial.py" src/compose/Serial.lean
python3 -B "$v2/compose/receipts.py" --sources
python3 -B "$here/stage.py" src
(cd src && awk 'NR>1 {print $6"  "$1".lean"}' "$here/runs.tsv" | sha256sum --quiet -c -)
if [[ ${1:-} == --preflight ]]; then exit 0; fi

mkdir lib logs
printf 'name = "compose4"\n' > lakefile.toml
export LEAN_PATH="$PWD/lib:$ref/lib:$base/lib:$bch:$backend/.lake/build/lib/lean"
for pkg in "$backend"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
python3 -B "$here/audit.py" --targets > logs/targets
while read -r n; do
  mkdir -p "lib/$(dirname "$n")" "logs/$(dirname "$n")"
  sha=$(sha256sum "src/$n.lean" | cut -d' ' -f1)
  "${scope[@]}" /usr/bin/time -o "logs/$n.time" -f "$n\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -o "lib/$n.olean" "src/$n.lean" \
    >"logs/$n.log" 2>&1 || { head -40 "logs/$n.log"; exit 1; }
  cat "logs/$n.time"
done < logs/targets
python3 -B "$here/audit.py"
diff -u "$here/axioms.txt" logs/axioms.txt
