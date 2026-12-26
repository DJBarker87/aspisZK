#!/usr/bin/env bash
# Compile Lean 4.36.0-rc2 prover-refine4 modules one at a time in capped systemd scopes.
# Fails on any error, warning, or sorryAx.
# Run from an isolated build workspace with src/ and lib/ and env vars:
#   AENEAS_LEAN, LEAN_BIN_DIR, PROVER_LIB (AspisV2Prover oleans),
#   PR2_LIB (prover-refine2 oleans), PR3_LIB (prover-refine3 oleans),
#   PRIV_LIB (Priv.* oleans), LEAN436_LIB (lean436 Sound/P10 oleans).
set -euo pipefail
a=${AENEAS_LEAN:?}
export PATH="${LEAN_BIN_DIR:?}:$PATH"
export LEAN_PATH="$PWD/lib${PR3_LIB:+:$PR3_LIB}${PR2_LIB:+:$PR2_LIB}${PROVER_LIB:+:$PROVER_LIB}${PRIV_LIB:+:$PRIV_LIB}${LEAN436_LIB:+:$LEAN436_LIB}:$a/.lake/build/lib/lean"
for pkg in "$a"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
mkdir -p logs
if [[ ! -e lakefile.toml ]]; then printf 'name = "prover_refine4"\n' > lakefile.toml; fi
for target in "$@"; do
  name=${target//\//.}
  mkdir -p "lib/$(dirname "$target")"
  sha=$(sha256sum "src/$target.lean" | cut -d' ' -f1)
  if [[ -f "lib/$target.olean" && -f "logs/$name.time" && -f "logs/$name.ok" ]]; then
    prev_sha=$(cat "logs/$name.ok")
    if [[ "$prev_sha" == "$sha" ]]; then
      continue
    fi
  fi
  rm -f "logs/$name.ok"
  status=0
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$name.time" -f "$target.lean\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -R src -o "lib/$target.olean" "src/$target.lean" \
    > "logs/$name.log" 2>&1 || status=$?
  tail -1 "logs/$name.time"
  if ((status)); then
    echo "FAIL $target (status=$status)"
    cat "logs/$name.log"
    exit "$status"
  fi
  if grep -Eq 'sorryAx|uses .sorry.|^.*: error:|^.*: warning:' "logs/$name.log"; then
    echo "FAIL $target (sorry, error, or warning in log)"
    cat "logs/$name.log"
    exit 1
  fi
  printf '%s\n' "$sha" > "logs/$name.ok"
done
