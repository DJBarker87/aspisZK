#!/usr/bin/env bash
# Run from the private build directory with cached dependency roots.
# Supports both main pass-5P targets (with BRIDGE_DEPS + FUNDS_DEPS) and
# clean frozen-PIN-3 verifier+pool targets (--pin3-cpi, zero stale d43f8547).
set -euo pipefail
: "${AENEAS_LEAN:?Set AENEAS_LEAN}" "${LEAN_BIN:?Set LEAN_BIN}"

MODE="main"
if [[ "${1:-}" == "--pin3-cpi" ]]; then
  MODE="pin3-cpi"
  shift
fi

W=$PWD
mkdir -p lib logs

AENEAS_LP="${AENEAS_LEAN}/.lake/build/lib/lean"
for pkg in "${AENEAS_LEAN}"/.lake/packages/*; do
  AENEAS_LP="${AENEAS_LP}:${pkg}/.lake/build/lib/lean"
done

if [[ "$MODE" == "pin3-cpi" ]]; then
  mkdir -p pin3-cpi/lib/AspisV2 pin3-cpi/lib/funds5p
  LP="${W}/pin3-cpi/lib:${W}/lib:${AENEAS_LP}"
  for mod in "$@"; do
    if [[ "$mod" == "funds5p.Pin3VerifierCpi" ]]; then
      src="pin3-cpi/src/Pin3VerifierCpi.lean"
      out="pin3-cpi/lib/funds5p/Pin3VerifierCpi.olean"
    else
      file=${mod//.//}
      src="pin3-cpi/src/${file}.lean"
      out="pin3-cpi/lib/${file}.olean"
    fi
    sha=$(sha256sum "$src" | cut -d' ' -f1)
    echo "Checking [pin3-cpi] $mod"
    systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      env LEAN_PATH="$LP" /usr/bin/time -f "STATS\t$mod\t%x\t%e\t%M\t%W\t$sha" \
      "$LEAN_BIN" -j1 -M7000 -DElab.async=false -o "$out" "$src" \
      >"logs/$mod.log" 2>&1 || { head -80 "logs/$mod.log"; exit 1; }
    tail -1 "logs/$mod.log"
    if [[ "$mod" == funds* || "$mod" == AspisV2* ]]; then
      if grep -E 'sorryAx|warning:|error:' "logs/$mod.log"; then exit 1; fi
    else
      if grep -E 'sorryAx|error:' "logs/$mod.log"; then exit 1; fi
    fi
  done
else
  : "${FUNDS_DEPS:?Set FUNDS_DEPS}" "${BRIDGE_DEPS:?Set BRIDGE_DEPS}"
  LP="${W}/lib:${BRIDGE_DEPS}:${FUNDS_DEPS}:${AENEAS_LP}"
  for mod in "$@"; do
    file=${mod//.//}
    mkdir -p "$(dirname "lib/${file}.olean")"
    src="src/${file}.lean"
    sha=$(sha256sum "$src" | cut -d' ' -f1)
    echo "Checking $mod"
    systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      env LEAN_PATH="$LP" /usr/bin/time -f "STATS\t$mod\t%x\t%e\t%M\t%W\t$sha" \
      "$LEAN_BIN" -j1 -M7000 -DElab.async=false -R src -o "lib/${file}.olean" "$src" \
      >"logs/$mod.log" 2>&1 || { head -80 "logs/$mod.log"; exit 1; }
    tail -1 "logs/$mod.log"
    if [[ "$mod" == funds* || "$mod" == AspisV2* ]]; then
      if grep -E 'sorryAx|warning:|error:' "logs/$mod.log"; then exit 1; fi
    else
      if grep -E 'sorryAx|error:' "logs/$mod.log"; then exit 1; fi
    fi
  done
fi
