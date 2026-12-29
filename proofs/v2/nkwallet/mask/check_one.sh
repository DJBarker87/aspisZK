#!/usr/bin/env bash
# Compile one single Lean module for nkwallet/mask inside a capped systemd scope
# (6G high, 8G max, 0 swap). Reuses pinned PIN-7 caches strictly read-only via
# LEAN_PATH and writes .olean outputs only into fresh local lib directories.
set -euo pipefail
: "${REPLAY:?}" "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"
: "${B3MODEL_LIB:?}" "${B3RANK_LIB:?}" "${COST3_LIB:?}"

m=${1:?module path without .lean (e.g. nkmodel/RankNK or nkwallet/mask/RankUpperNK)}
pkg=${2:-mask_lib}
[[ $m =~ ^[A-Za-z0-9_/]+$ ]]
[[ $pkg =~ ^[A-Za-z0-9_]+$ ]]

r="$REPLAY/run"
mkdir -p "$pkg/lib/$(dirname "$m")" logs
test ! -L "$pkg" && test ! -L "$pkg/lib"

export PATH="$LEAN_BIN_DIR:$PATH"
lp=""
for d in mask_lib nkmodel_lib; do
  if [[ -d "$PWD/$d/lib" ]]; then
    lp="${lp:+$lp:}$PWD/$d/lib"
  fi
done
if [[ ":$lp:" != *":$PWD/$pkg/lib:"* ]]; then
  lp="$PWD/$pkg/lib${lp:+:$lp}"
fi
for d in fix11 complete10 expiry6 link10 proof10 proof9 proof8 proof6 proof5 proof4 proof3 proof local client ext10 keys12; do
  if [[ -d "$r/$d/lib" ]]; then
    lp="$lp:$r/$d/lib"
  fi
done
lp="$lp:$r/cone_lib:$COST3_LIB:$REPLAY/pin5_base/lib:$BCHLINK_LIB:$B3MODEL_LIB:$B3RANK_LIB"
lp="$lp:$AENEAS_LEAN/.lake/build/lib/lean"
for d in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done

safe_name=${m//\//__}
sha=$(sha256sum "src/$m.lean" | cut -d' ' -f1)
printf 'name = "nkw_mask"\n' > lakefile.toml

systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "$m\t%x\t%e\t%M\t%W\t$sha" -o "logs/$safe_name.time" \
  env LEAN_PATH="$lp" lake env lean -j1 -M7000 -DElab.async=false -R src \
    -o "$pkg/lib/$m.olean" "src/$m.lean" >"logs/$safe_name.log" 2>&1 || {
    cat "logs/$safe_name.time" 2>/dev/null || true
    tail -80 "logs/$safe_name.log"
    exit 1
  }
cat "logs/$safe_name.time"
if grep -E 'sorryAx|uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler|: error:' "logs/$safe_name.log"; then
  echo "FAILED audit grep on logs/$safe_name.log" >&2
  exit 1
fi
