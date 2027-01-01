#!/usr/bin/env bash
# Step 4b: re-check funds11.EmptyRoots24 (pinned source, unchanged) and the full-swap
# funds11.Poseidon24Ref against the new AspisV2Pool translation in lean/lib.
# The 908 other modules of their closure are read from the PIN-10 job's cone objects, whose
# sources match the PIN-9 selection digests for every one of them (cmp10.py); its AspisV2Pool,
# AspisV2PoolPin10 and funds11 object directories are NOT on LEAN_PATH.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
L=$W/lean; B=$W/../pin10.work/lean-b
lp=$L/lib
for r in pin5_base run/pin5_below10 run/vref10 namespaces/AspisV2 namespaces/AspisV2Prover namespaces/d1sound namespaces/fgred namespaces/fwd8 namespaces/model; do lp=$lp:$B/$r/lib; done
lp=$lp:$W/../bchlink.zCi22z5M/lib:$AENEAS_LEAN/.lake/build/lib/lean
for d in "$AENEAS_LEAN"/.lake/packages/*; do lp=$lp:$d/.lake/build/lib/lean; done
mkdir -p "$L/src/funds11" "$L/lib/funds11"
E=$W/../maincand/lean/run/main_cone10/src/funds11/EmptyRoots24.lean
echo "5b23c6621fbdd996d5760e3f1556daf00c30e2aa24506a21de74348d10a2a2a0  $E" | sha256sum -c - || exit 1
cp "$E" "$L/src/funds11/EmptyRoots24.lean"
cp "$W/kit/Poseidon24Ref.swap.lean" "$L/src/funds11/Poseidon24Ref.lean"
(cd "$L/src" && sha256sum funds11/*.lean) | tee -a "$L/src.sha256"
for m in ${@:-funds11.EmptyRoots24 funds11.Poseidon24Ref}; do
  f=${m//.//}
  (cd "$L" && LEAN_PATH=$lp scope lean_$m "$(dirname "$LEAN_BIN")/lean" -j1 -M7000 -DElab.async=false \
     -R src -o "lib/$f.olean" "src/$f.lean") || { grep -m20 -A8 "error" "$W/logs/lean_$m.log"; exit 1; }
  grep -E "depends on axioms|sorry" "$W/logs/lean_$m.log" | cut -c1-300
done
