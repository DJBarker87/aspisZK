#!/usr/bin/env bash
# Compile one single Lean module inside a capped systemd scope (6G high, 8G max, 0 swap).
# Reuses read-only PIN-7 maincand, bchlink, cost3, b3model, b3rank, and Aeneas .olean
# directories strictly via LEAN_PATH and writes objects only into fresh local lib dirs.
set -euo pipefail
: "${REPLAY:?}" "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"

m=${1:?module path without .lean (e.g. AspisV2ProverPin8/Funs or nkwallet/join/ProverParityNK)}
pkg=${2:-nkw_join_lib}
[[ $m =~ ^[A-Za-z0-9_/]+$ ]]
[[ $pkg =~ ^[A-Za-z0-9_]+$ ]]

r="$REPLAY/run"
mkdir -p "$pkg/lib/$(dirname "$m")" logs
test ! -L "$pkg" && test ! -L "$pkg/lib"

export PATH="$LEAN_BIN_DIR:$PATH"
lp=""
for d in nkw_join_lib nkw_arith_lib nkw_mask_lib nkrefine_lib pin8_lib nkmodel_lib tree16_lib; do
  if [[ -d "$PWD/$d/lib" ]]; then
    lp="${lp:+$lp:}$PWD/$d/lib"
  fi
done
if [[ ":$lp:" != *":$PWD/$pkg/lib:"* ]]; then
  lp="$PWD/$pkg/lib${lp:+:$lp}"
fi
for d in fix11 complete10 expiry6 link10 proof10 proof9 proof8 proof6 proof5 proof4 proof3 proof local client arith10 join10 main_cone10 pin5_vref10 vref10 pin5_above10 bal10 pin5_below10 main_clean10 ext10 keys12; do
  if [[ -d "$r/$d/lib" ]]; then
    lp="$lp:$r/$d/lib"
  fi
done
lp="$lp:$r/cone_lib"
if [[ -n "${COST3_LIB:-}" && -d "$COST3_LIB" ]]; then lp="$lp:$COST3_LIB"; fi
lp="$lp:$REPLAY/pin5_base/lib:$BCHLINK_LIB"
if [[ -n "${B3MODEL_LIB:-}" && -d "$B3MODEL_LIB" ]]; then lp="$lp:$B3MODEL_LIB"; fi
if [[ -n "${B3RANK_LIB:-}" && -d "$B3RANK_LIB" ]]; then lp="$lp:$B3RANK_LIB"; fi
lp="$lp:$AENEAS_LEAN/.lake/build/lib/lean"
for d in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done

safe_name=${m//\//__}
sha=$(sha256sum "src/$m.lean" | cut -d' ' -f1)
printf 'name = "nkw_join"\n' > lakefile.toml

systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "$m\t%x\t%e\t%M\t%W\t$sha" -o "logs/$safe_name.time" \
  env LEAN_PATH="$lp" lake env lean -j1 -M7000 -DElab.async=false -R src \
    -o "$pkg/lib/$m.olean" "src/$m.lean" >"logs/$safe_name.log" 2>&1 || {
    cat "logs/$safe_name.time" 2>/dev/null || true
    head -80 "logs/$safe_name.log"
    exit 1
  }
cat "logs/$safe_name.time"
if grep -E 'sorryAx|uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler|: error:' "logs/$safe_name.log"; then
  echo "FAILED audit grep on logs/$safe_name.log" >&2
  exit 1
fi
