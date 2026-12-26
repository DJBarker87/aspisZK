#!/usr/bin/env bash
# Run in a fresh directory with the checked PIN-5 dependencies on read-only paths.
set -euo pipefail
v2=$(cd "$(dirname "$0")/.." && pwd)
unset PYTHONOPTIMIZE
export PATH="${LEAN_BIN_DIR:?}:$PATH"
main=$(realpath "${MAIN:?}")
attempt=$(realpath "${ATTEMPT:?}")
prior=$(realpath "${PRIOR:?}")
for root in "$main" "$attempt" "$prior"; do
  [[ -d "$root/lib" && ! -L "$root/lib" && "$root" != "$PWD" ]]
done
(cd "$main/src" && grep '/Funs.lean$' "$v2/pin18/pin18-raw-lean.sha256" | sed -E 's#  [^/]+/raw/#  #' | sha256sum -c -)
if [[ ! -f lakefile.toml ]]; then
  [[ -z "$(ls -A .)" ]]
  mkdir lib logs src
  printf 'name = "coupling9"\n' >lakefile.toml
fi
[[ ! -L lib && ! -L logs && ! -L src ]]
export LEAN_PATH="$PWD/lib:$attempt/lib:$prior/lib:$main/lib:${BCHLINK_LIB:?}:${AENEAS_LEAN:?}/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
if [[ "$#" == 1 && "$1" == audit ]]; then
  exec python3 -B "$v2/coupling9/audit.py"
fi
if [[ "$#" == 0 ]]; then
  set -- Bridge9 Wallet9 Rank9 Joint9 Words9 Scan9 Encode8 Calls8 Schedule8 Events8 \
    Used9 Cut9 Last9 Decide9 Gap9 Interleave9 Mass9 ComposeCoupled
fi
python3 -B "$v2/coupling9/stage.py"
for name in "$@"; do
  [[ "$name" =~ ^[A-Za-z][A-Za-z0-9]*$ && ! -L "lib/$name.olean" && ! -L "src/$name.lean" ]]
  file=src/$name.lean
  case "$name" in
    Cut9|Words9|Encode8|Calls8|Schedule8|Events8) ;;
    *) cp "$v2/coupling9/$name.lean" "$file" ;;
  esac
  sha=$(sha256sum "$file" | cut -d' ' -f1)
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$name.olean" "$file" \
    >"logs/$name.log" 2>&1 || { grep -A15 -m3 -E "error:|error\(" "logs/$name.log" || head -40 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
  if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$name.log"; then exit 1; fi
done
