#!/usr/bin/env bash
# Compile one single Lean module for complete9 inside a capped systemd scope
# (MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, -j1).
# Places PIN-7 joint crate objects (AspisV2Pool 25c09b9f, AspisV2 34321ed9 / Types 7d48aec5,
# AspisV2Prover 16506334, Vault7) ahead of AspisV2-free pure math caches so Lean's .olean
# hash verification enforces zero pin mixing.
set -euo pipefail
: "${PIN7_JOINT:?}" "${PURE_BASE_LIB:?}" "${KEYS12_LIB:?}" "${B3RANK_LIB:?}" "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"

m=${1:?module path without .lean (e.g. AspisV2Pin8/Funs or complete9/Types9)}
pkg=${2:-complete9_lib}
[[ $m =~ ^[A-Za-z0-9_/]+$ ]]
[[ $pkg =~ ^[A-Za-z0-9_]+$ ]]

mkdir -p "$pkg/lib/$(dirname "$m")" logs
test ! -L "$pkg" && test ! -L "$pkg/lib"

export PATH="$LEAN_BIN_DIR:$PATH"
lp=""
for d in complete9_lib pin8_lib tree16_lib; do
  if [[ -d "$PWD/$d/lib" ]]; then
    lp="${lp:+$lp:}$PWD/$d/lib"
  fi
done
if [[ ":$lp:" != *":$PWD/$pkg/lib:"* ]]; then
  lp="$PWD/$pkg/lib${lp:+:$lp}"
fi
# PIN-7 joint crates FIRST (AspisV2Pool 25c09b9f, AspisV2 34321ed9, AspisV2Prover 16506334, Vault7)
lp="$lp:$PIN7_JOINT/pool/lib:$PIN7_JOINT/verifier/lib:$PIN7_JOINT/prover/lib:$PIN7_JOINT/proof/lib"
# Pure AspisV2-free math/model/rank/keytree libraries
lp="$lp:$KEYS12_LIB:$B3RANK_LIB:$PURE_BASE_LIB:$BCHLINK_LIB"
lp="$lp:$AENEAS_LEAN/.lake/build/lib/lean"
for d in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done

safe_name=${m//\//__}
sha=$(sha256sum "src/$m.lean" | cut -d' ' -f1)
printf 'name = "complete9"\n' > lakefile.toml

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
