#!/usr/bin/env bash
set -euo pipefail
export PATH="${LEAN_BIN_DIR:?}:$PATH"
base="${BCHLINK_LIB:?}:${AENEAS_LEAN:?}/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do base="$base:$pkg"; done
export LEAN_PATH="$PWD/lib:${IMPORTS:-$MAIN/lib}:$base"
for m in "$@"; do
  f="src/$m.lean"
  sha=$(sha256sum "$f" | cut -d' ' -f1)
  # resume: skip a module whose object and receipt carry the current source digest
  # (an import with a newer object on the search path makes the object stale; an empty directory compiles everything)
  stale=0
  if [[ -f "lib/$m.olean" ]]; then
    IFS=: read -ra lp_dirs <<< "$LEAN_PATH"
    for imp in $(sed -nE 's/^(public )?import ([A-Za-z0-9_.]+).*/\2/p' "$f"); do
      rel="${imp//.//}.olean"
      for d in "${lp_dirs[@]}"; do
        if [[ -f "$d/$rel" ]]; then [[ "$d/$rel" -nt "lib/$m.olean" ]] && stale=1; break; fi
      done
    done
  fi
  if [[ $stale == 0 && -f "lib/$m.olean" && -f "logs/$m.time" && $(cut -f6 "logs/$m.time") == "$sha" && $(cut -f2 "logs/$m.time") == 0 ]]; then
    echo "skip $m"; continue
  fi
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$m.time" -f "$m\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$m.olean" "$f" \
    >"logs/$m.log" 2>&1 || { head -55 "logs/$m.log"; exit 1; }
  cat "logs/$m.time"
  if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$m.log"; then exit 1; fi
done
