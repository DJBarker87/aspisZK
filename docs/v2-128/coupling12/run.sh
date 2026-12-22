#!/usr/bin/env bash
set -euo pipefail
export PATH="${LEAN_BIN_DIR:?}:$PATH"
base="${BCHLINK_LIB:?}:${AENEAS_LEAN:?}/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do base="$base:$pkg"; done
export LEAN_PATH="$PWD/lib:${IMPORTS:-$MAIN/lib}:$base"
for m in "$@"; do
  f="src/$m.lean"
  sha=$(sha256sum "$f" | cut -d' ' -f1)
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$m.time" -f "$m\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$m.olean" "$f" \
    >"logs/$m.log" 2>&1 || { head -55 "logs/$m.log"; exit 1; }
  cat "logs/$m.time"
  if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$m.log"; then exit 1; fi
done
