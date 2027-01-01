#!/usr/bin/env bash
# Step 2b: link the crate-namespace equality to the pinned V2-PIN-9 funds11.Poseidon24Ref by rfl.
# Separate object directory (lean-ref/lib) holding only the crate translation, the crate proof and
# poolswap.PoseidonEquiv; funds11.Poseidon24Ref and its closure (PIN-9 AspisV2Pool 25c09b9f) are
# read from the PIN-10 job's cone objects. The full-swap AspisV2Pool (lean/lib) is NOT on this path.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
L=$W/lean-ref; B=$W/../pin10.work/lean-b
mkdir -p "$L/src/poolswap" "$L/src/SolmathFields" "$L/lib"
cp "$W/lean/src/SolmathFields/"*.lean "$L/src/SolmathFields/"; cp "$W/lean/src/Poseidon.lean" "$L/src/"
cp "$W/kit/PoseidonEquiv.lean" "$W/kit/PoseidonEquivRef.lean" "$L/src/poolswap/"
lp=$L/lib
for r in pin5_base run/pin5_below10 run/vref10 namespaces/AspisV2 namespaces/AspisV2Pool namespaces/AspisV2Prover namespaces/d1sound namespaces/fgred namespaces/funds11 namespaces/fwd8 namespaces/model; do lp=$lp:$B/$r/lib; done
lp=$lp:$W/../bchlink.zCi22z5M/lib:$AENEAS_LEAN/.lake/build/lib/lean
for d in "$AENEAS_LEAN"/.lake/packages/*; do lp=$lp:$d/.lake/build/lib/lean; done
sha256sum "$B/namespaces/AspisV2Pool/src/AspisV2Pool/Funs.lean" "$B/namespaces/funds11/src/funds11/Poseidon24Ref.lean" 2>/dev/null | sed "s|$B/||"
for m in ${@:-SolmathFields.Types SolmathFields.Funs Poseidon poolswap.PoseidonEquiv poolswap.PoseidonEquivRef}; do
  f=${m//.//}; mkdir -p "$(dirname "$L/lib/$f")"
  (cd "$L" && LEAN_PATH=$lp scope leanref_$m "$(dirname "$LEAN_BIN")/lean" -j1 -M7000 -DElab.async=false \
     -R src -o "lib/$f.olean" "src/$f.lean") || { grep -m20 -A8 "error" "$W/logs/leanref_$m.log"; exit 1; }
  grep -E "depends on axioms|sorry" "$W/logs/leanref_$m.log" | cut -c1-300
done
