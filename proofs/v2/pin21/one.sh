#!/usr/bin/env bash
# Compile one changed module. The generated sources and each package's objects
# live under joint/, separate from the standalone emissions.
set -euo pipefail
: "${LEAN_BIN:?}" "${AENEAS_LEAN:?}"
m=${1:?module}
[[ $m =~ ^(AspisV2(Prover|Pool)?/)?[A-Za-z0-9_]+$ ]]
p=$(cd "$(dirname "$0")" && pwd)
test ! -L joint
cd joint
(cd src && sha256sum --quiet -c "$p/joint.sha256")
case "$m" in
    AspisV2/*) pkg=verifier ;;
    AspisV2Prover/*) pkg=prover ;;
    AspisV2Pool/*) pkg=pool ;;
    *) pkg=proof ;;
esac
for dir in pool verifier prover proof; do
    test ! -L "$dir" && test ! -L "$dir/lib" || exit 1
done
test ! -L "$pkg/lib/${m%/*}" && test ! -L "$pkg/lib/$m.olean" || exit 1
mkdir -p "$(dirname "$pkg/lib/$m.olean")" "$(dirname "logs/$m.time")"
printf 'name = "pin7joint"\n' > lakefile.toml
lp="$PWD/proof/lib:$PWD/pool/lib:$PWD/verifier/lib:$PWD/prover/lib:$AENEAS_LEAN/.lake/build/lib/lean"
for d in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do lp="$lp:$d"; done
export PATH="$(dirname "$LEAN_BIN"):$PATH"
sha=$(sha256sum "src/$m.lean" | cut -d' ' -f1)
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "$m\t%x\t%e\t%M\t%W\t$sha" -o "logs/$m.time" \
  env LEAN_PATH="$lp" lake env lean -j1 -M7000 -DElab.async=false -R src \
    -o "$pkg/lib/$m.olean" "src/$m.lean" >"logs/$m.log" 2>&1 || {
      cat "logs/$m.time"; head -24 "logs/$m.log"; exit 1; }
cat "logs/$m.time"
if grep -E 'sorryAx|uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler|: error:' "logs/$m.log"; then exit 1; fi
