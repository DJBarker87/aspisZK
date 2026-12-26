#!/usr/bin/env bash
# Run in a new directory on a case-sensitive build host.
set -euo pipefail
v2=$(cd "$(dirname "$0")/.." && pwd)
base=$(realpath "${PIN5_BASE:?}")
backend=$(realpath "${AENEAS_LEAN:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
for p in AspisV2 AspisV2Prover; do
  (cd "$base/src" && grep "/$p/Funs.lean$" "$v2/pin18/pin18-raw-lean.sha256" | sed -E "s#  [^/]+/raw/#  #" | sha256sum -c -)
done
if [[ ! -e lakefile.toml ]]; then
  mkdir lib src logs
  printf 'name = "wallet5"\n' >lakefile.toml
  cp "$v2/retry5/Driver.lean" "$v2/coupling/"{Seed,Parametric,Running,Stopping,ClientRun,Adaptive}.lean src/
  cp "$v2/coupling4/"{Capacity,ReservationGap}.lean src/
  python3 -B "$v2/coupling/stage.py"
fi
[[ -d lib && ! -L lib && -d src && ! -L src && ! -L logs ]]
export LEAN_PATH="$PWD/lib:$base/lib:${BCHLINK_LIB:?}:$backend/.lake/build/lib/lean"
for pkg in "$backend"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
for name in "$@"; do
  [[ "$name" =~ ^[A-Za-z][A-Za-z0-9]*$ && ! -e "$base/lib/$name.olean" && ! -L "lib/$name.olean" ]]
  file=src/$name.lean
  if [[ -f "$v2/coupling5/$name.lean" ]]; then
    cp "$v2/coupling5/$name.lean" "$file"
  fi
  sha=$(sha256sum "$file" | cut -d' ' -f1)
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$name.olean" "$file" \
    >"logs/$name.log" 2>&1 || { head -65 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
  if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$name.log"; then exit 1; fi
done
