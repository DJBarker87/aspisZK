#!/usr/bin/env bash
# POOLCAP focused Lean compiles: one module per capped scope, fresh object directory lean/lib.
# LEAN_PATH: own lib, then the PIN-6/7/9-identical pin5_base objects (verifier-side modules only, as the swap job used), then Aeneas.
# Sources: base Pool translation (full swap, emit-swap of the swap job: Types f65a8e5d, Funs 0e967624),
# the PIN-7 joint extern files (as the swap job used), the POOLCAP Funs (emit-capswap) staged as
# namespace AspisV2Pool.Cap in module AspisV2PoolCap.Funs on the base Types and externs, and kitcap/lean/*.lean.
# usage: leancap.sh W stage | leancap.sh W MODULE...
set -uo pipefail
W=$(realpath "$1"); shift
source "$W/common.sh"
L=$W/lean; mkdir -p "$L/src" "$L/lib" "$W/logs"
lp=$L/lib:$W/../maincand/lean/pin5_base/lib:$AENEAS_LEAN/.lake/build/lib/lean
for d in "$AENEAS_LEAN"/.lake/packages/*; do lp=$lp:$d/.lake/build/lib/lean; done
if [ "${1:-}" = stage ]; then
  J=$W/../pin7.1UutDGxL/joint/src/AspisV2Pool; S=$W/../poolswap2.work/emit-swap/raw/AspisV2Pool
  mkdir -p "$L/src/AspisV2Pool" "$L/src/AspisV2PoolCap" "$L/src/poolcap"
  cp "$J/TypesExternal.lean" "$J/FunsExternal.lean" "$S/Types.lean" "$S/Funs.lean" "$L/src/AspisV2Pool/"
  python3 - "$W/emit-capswap/raw/AspisV2Pool/Funs.lean" "$L/src/AspisV2PoolCap/Funs.lean" <<'PY'
import sys
t = open(sys.argv[1]).read()
for m in ("public import AspisV2Pool.Types", "public import AspisV2Pool.FunsExternal", "namespace AspisV2Pool\n", "end AspisV2Pool\n"):
    assert t.count(m) == 1, m
t = t.replace("namespace AspisV2Pool\n", "namespace AspisV2Pool.Cap\n", 1).replace("end AspisV2Pool\n", "end AspisV2Pool.Cap\n", 1)
open(sys.argv[2], "w").write(t)
PY
  cp "$W"/kitcap/lean/*.lean "$L/src/poolcap/"
  (cd "$L/src" && sha256sum AspisV2Pool/*.lean AspisV2PoolCap/*.lean poolcap/*.lean) | tee "$L/src.sha256"
  exit 0
fi
for m in "$@"; do
  f=${m//.//}
  mkdir -p "$(dirname "$L/lib/$f")"
  (cd "$L" && LEAN_PATH=$lp scope lean_$m "$(dirname "$LEAN_BIN")/lean" -j1 -M7000 -DElab.async=false \
     -R src -o "lib/$f.olean" "src/$f.lean") || { grep -m30 "error" "$W/logs/lean_$m.log"; exit 1; }
  grep -E "depends on axioms|sorry" "$W/logs/lean_$m.log" | head -40
done
