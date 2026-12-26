#!/usr/bin/env bash
# Run from the directory containing the fresh PIN-5 stage and its src/ tree.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
base=$(realpath "${PIN5_BASE:?}")
backend=$(realpath "${AENEAS_LEAN:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
if [[ ! -e lakefile.toml ]]; then
  mkdir lib logs
  printf 'name = "coupling"\n' > lakefile.toml
  (cd src && sha256sum --quiet -c "$v2/port5b/compiled6.sha256" &&
    sha256sum --quiet -c "$v2/prover-refine5/compiled.sha256")
fi
[[ -d lib && ! -L lib ]]
for p in AspisV2 AspisV2Prover; do
  cmp "src/$p/Funs.lean" "$base/src/$p/Funs.lean"
done
export LEAN_PATH="$PWD/lib:$base/lib:${BCHLINK_LIB:?}:$backend/.lake/build/lib/lean"
for pkg in "$backend"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
cp "$v2/retry5/Driver.lean" src/
for overlay in "$here"/*.lean; do
  stem=$(basename "$overlay" .lean)
  if [[ -e "$base/lib/$stem.olean" ]]; then
    echo "Overlay would shadow cached module $stem" >&2
    exit 1
  fi
  cp "$overlay" src/
done
python3 -B "$here/stage.py"
for name in "$@"; do
  src="src/$name.lean"
  sha=$(sha256sum "$src" | cut -d' ' -f1)
  "${scope[@]}" /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$name.olean" "$src" \
    >"logs/$name.log" 2>&1 || { head -80 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
  if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$name.log"; then exit 1; fi
done
