#!/usr/bin/env bash
# Single-file Lean 4.36.0-rc2 check for AspisV2Wrap2, Wrap2Step3, Rel2RelBrowserV2, and Wrap2Audit
# against read-only V2-PIN-5 + V2-PIN-5R5/clientproof4 libraries in a fresh object directory.
#
# Required environment variables:
#   WORK_DIR     Fresh empty output directory
#   PIN5_BASE    Read-only V2-PIN-5 workspace (AspisV2 323ccaad, AspisV2Prover 6dd16b61)
#   MAIN         Read-only V2-PIN-5 Pool workspace (AspisV2Pool 5b6689ea)
#   COUPLING15   Read-only coupling15 workspace (bal/lib/Model12.olean, join/lib/Bound15.olean)
#   CP4_DIR      Read-only clientproof4 build directory (client/lib, local/lib, proof/lib, proof3/lib, proof4/lib)
#   BCHLINK_LIB  Read-only BCHLink lib/ directory
#   AENEAS_LEAN  Native Aeneas backends/lean tree with compiled objects
#   LEAN_BIN     Lean 4.36.0-rc2 executable
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)

: "${WORK_DIR:?set WORK_DIR to a fresh directory}"
: "${PIN5_BASE:?set PIN5_BASE}"
: "${MAIN:?set MAIN}"
: "${COUPLING15:?set COUPLING15}"
: "${CP4_DIR:?set CP4_DIR}"
: "${BCHLINK_LIB:?set BCHLINK_LIB}"
: "${AENEAS_LEAN:?set AENEAS_LEAN}"
: "${LEAN_BIN:?set LEAN_BIN}"

# Verify all four pinned translations read-only before trusting any .olean cache.
printf '%s  %s\n' \
  "323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d" "$PIN5_BASE/src/AspisV2/Funs.lean" \
  "6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8" "$PIN5_BASE/src/AspisV2Prover/Funs.lean" \
  "5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08" "$MAIN/src/AspisV2Pool/Funs.lean" \
  "dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c" "$CP4_DIR/client/src/AspisV2Client/Funs.lean" \
  | sha256sum -c - >/dev/null

mkdir -p "$WORK_DIR/src/AspisV2Wrap2" "$WORK_DIR/lib/AspisV2Wrap2" "$WORK_DIR/logs"
cp "$here/raw/AspisV2Wrap2/Types.lean" "$WORK_DIR/src/AspisV2Wrap2/Types.lean"
cp "$here/raw/AspisV2Wrap2/Funs.lean" "$WORK_DIR/src/AspisV2Wrap2/Funs.lean"
cp "$here/AspisV2Wrap2/TypesExternal.lean" "$WORK_DIR/src/AspisV2Wrap2/TypesExternal.lean"
cp "$here/AspisV2Wrap2/FunsExternal.lean" "$WORK_DIR/src/AspisV2Wrap2/FunsExternal.lean"
cp "$here/Wrap2Step3.lean" "$WORK_DIR/src/Wrap2Step3.lean"
cp "$here/Rel2RelBrowserV2.lean" "$WORK_DIR/src/Rel2RelBrowserV2.lean"
cp "$here/Wrap2Audit.lean" "$WORK_DIR/src/Wrap2Audit.lean"

lp="$WORK_DIR/lib:$CP4_DIR/proof4/lib:$CP4_DIR/proof3/lib:$CP4_DIR/proof/lib:$CP4_DIR/local/lib:$CP4_DIR/client/lib:$COUPLING15/join/lib:$COUPLING15/bal/lib:$PIN5_BASE/lib:$MAIN/lib:$BCHLINK_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for p in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d $p ]] && lp="$lp:$p"
done

"$LEAN_BIN" --version | grep -F 'version 4.36.0-rc2,'
printf "target\texit\twall_s\tpeak_rss_kib\tswaps\tsha256\n" > "$WORK_DIR/runs.tsv"
for m in AspisV2Wrap2/TypesExternal AspisV2Wrap2/Types AspisV2Wrap2/FunsExternal AspisV2Wrap2/Funs Wrap2Step3 Rel2RelBrowserV2 Wrap2Audit; do
  sha=$(sha256sum "$WORK_DIR/src/$m.lean" | awk '{print $1}')
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "$m\t%x\t%e\t%M\t%W\t$sha" -o "$WORK_DIR/logs/$(basename "$m").time" \
    env LEAN_PATH="$lp" "$LEAN_BIN" -j1 -M7000 -DElab.async=false -DmaxErrors=100 \
      -R "$WORK_DIR/src" -o "$WORK_DIR/lib/$m.olean" "$WORK_DIR/src/$m.lean" \
    >"$WORK_DIR/logs/$(basename "$m").log" 2>&1 || { echo "FAILED $m"; tail -n 60 "$WORK_DIR/logs/$(basename "$m").log"; exit 1; }
  cat "$WORK_DIR/logs/$(basename "$m").time" | tee -a "$WORK_DIR/runs.tsv"
  if grep -E 'sorryAx|uses .sorry.|: error:' "$WORK_DIR/logs/$(basename "$m").log"; then
    echo "Unexpected sorry or error in $m" >&2
    exit 1
  fi
done
cp "$WORK_DIR/logs/Wrap2Audit.log" "$WORK_DIR/axioms.txt"
echo "=== AspisV2Wrap2 + Wrap2Step3 + Rel2RelBrowserV2 + Wrap2Audit OK ==="
