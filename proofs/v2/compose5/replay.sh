#!/usr/bin/env bash
# In a fresh parent containing vref/src and build/src as described in COMPOSE.md.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$PWD
base=$(realpath "${PIN5_BASE:?}")
backend=$(realpath "${AENEAS_LEAN:?}")
bch=$(realpath "${BCHLINK_LIB:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
[[ $# == 0 || ( $# == 1 && $1 == --preflight ) ]]
for pkg in AspisV2 AspisV2Prover; do
  cmp "build/src/$pkg/Funs.lean" "$base/src/$pkg/Funs.lean"
  cmp "build/src/$pkg/Funs.lean" "vref/src/$pkg/Funs.lean"
done
(cd "$base/src" && sha256sum --quiet -c "$here/../port5b/compiled6.sha256")
(cd build/src && sha256sum --quiet -c "$here/../prover-refine5/compiled.sha256")
cmp "$bch/../src/BCHLink/Proximity.lean" "$here/../bchlink/BCHLink/Proximity.lean"
"${scope[@]}" python3 -B "$here/check.py"
python3 -B "$here/generate.py" build/src
for tree in vref build; do
  manifest="$here/runs.tsv"
  if [[ $tree == vref ]]; then manifest="$here/verifier-runs.tsv"; fi
  (cd "$tree/src" && awk 'NR>1 {print $6"  "$1".lean"}' "$manifest" | sha256sum --quiet -c -)
  for x in lib logs .lake lakefile.toml lake-manifest.json; do
    [[ ! -e $tree/$x && ! -L $tree/$x ]] || { echo "Expected a fresh $tree" >&2; exit 1; }
  done
done
(cd build && python3 -B -c 'import runpy,sys;runpy.run_path(sys.argv[1])["isolation"]()' "$here/../compose4/audit.py")
if [[ ${1:-} == --preflight ]]; then exit 0; fi
awk 'NR>1 && NR<=256 {print $1}' "$here/verifier-runs.tsv" >vref/order
awk 'NR>256 {print $1}' "$here/verifier-runs.tsv" >fixture_order
awk 'NR>1 && $1 !~ /^compose5\// {print $1}' "$here/runs.tsv" >build/targets
for tree in vref build; do
  cd "$root/$tree"
  mkdir lib logs
  printf 'name = "%s"\n' "$tree" >lakefile.toml
  manifest="$here/verifier-runs.tsv"
  export LEAN_PATH="$PWD/lib"
  if [[ $tree == build ]]; then
    LEAN_PATH="$LEAN_PATH:$root/vref/lib"
    manifest="$here/runs.tsv"
  fi
  LEAN_PATH="$LEAN_PATH:$base/lib:$bch:$backend/.lake/build/lib/lean"
  for pkg in "$backend"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$pkg"; done
  while read -r n; do
    mkdir -p "lib/$(dirname "$n")" "logs/$(dirname "$n")"
    sha=$(sha256sum "src/$n.lean" | cut -d' ' -f1)
    "${scope[@]}" /usr/bin/time -o "logs/$n.time" -f "$n\t%x\t%e\t%M\t%W\t$sha" \
      lake env lean -j1 -M7000 -DElab.async=false -o "lib/$n.olean" "src/$n.lean" \
      >"logs/$n.log" 2>&1 || { head -40 "logs/$n.log"; exit 1; }
    cat "logs/$n.time"
  done < <(awk 'NR>1 {print $1}' "$manifest")
done
cd "$root"
python3 -B "$here/audit.py"
diff -u "$here/axioms.txt" axioms.txt
