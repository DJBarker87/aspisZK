#!/usr/bin/env bash
# Single-file Lean 4.36.0-rc2 check for AspisV2Wrap4, Wrap4Predicate, Wrap4Step4,
# Wrap4Witness, Wrap4WitnessAudit, Rel2RelBrowserV4, and Wrap4Audit against read-only
# V2-PIN-5 + V2-PIN-5R5/clientproof6 + V2-PIN-5 compose6/vref libraries in a fresh object directory.
#
# Required environment variables:
#   WORK_DIR     Fresh empty output directory
#   PIN5_BASE    Read-only V2-PIN-5 workspace (AspisV2 323ccaad, AspisV2Prover 6dd16b61)
#   MAIN         Read-only V2-PIN-5 Pool workspace (AspisV2Pool 5b6689ea)
#   VREF         Read-only V2-PIN-5 verifier-iff workspace (iff/TopIff.olean, iff/AcceptingFixture.olean)
#   COUPLING15   Read-only coupling15/arith workspace (bal/lib, join/lib)
#   CP4_DIR      Read-only clientproof6 build directory (client/lib, local/lib, proof/lib, proof3/lib, proof4/lib)
#   BCHLINK_LIB  Read-only BCHLink lib/ directory
#   AENEAS_LEAN  Native Aeneas backends/lean tree with compiled objects
#   LEAN_BIN     Lean 4.36.0-rc2 executable
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)

: "${WORK_DIR:?set WORK_DIR to a fresh directory}"
: "${PIN5_BASE:?set PIN5_BASE}"
: "${MAIN:?set MAIN}"
: "${VREF:?set VREF}"
: "${COUPLING15:?set COUPLING15}"
: "${CP4_DIR:?set CP4_DIR}"
: "${BCHLINK_LIB:?set BCHLINK_LIB}"
: "${AENEAS_LEAN:?set AENEAS_LEAN}"
: "${LEAN_BIN:?set LEAN_BIN}"

# Verify all four pinned translations read-only before trusting any .olean cache.
printf '%s  %s\n' \
  "6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4" "$PIN5_BASE/src/AspisV2/Funs.lean" \
  "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267" "$PIN5_BASE/src/AspisV2Prover/Funs.lean" \
  "3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51" "$MAIN/src/AspisV2Pool/Funs.lean" \
  "dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c" "$CP4_DIR/client/src/AspisV2Client/Funs.lean" \
  | sha256sum -c - >/dev/null

mkdir -p "$WORK_DIR/src/AspisV2Wrap4" "$WORK_DIR/lib/AspisV2Wrap4" "$WORK_DIR/logs"
cp "$here/raw/AspisV2Wrap4/Types.lean" "$WORK_DIR/src/AspisV2Wrap4/Types.lean"
cp "$here/raw/AspisV2Wrap4/Funs.lean" "$WORK_DIR/src/AspisV2Wrap4/Funs.lean"
cp "$here/AspisV2Wrap4/TypesExternal.lean" "$WORK_DIR/src/AspisV2Wrap4/TypesExternal.lean"
cp "$here/AspisV2Wrap4/FunsExternal.lean" "$WORK_DIR/src/AspisV2Wrap4/FunsExternal.lean"
cp "$here/Wrap4Predicate.lean" "$WORK_DIR/src/Wrap4Predicate.lean"
cp "$here/Wrap4Step4.lean" "$WORK_DIR/src/Wrap4Step4.lean"
cp "$here/Wrap4Witness.lean" "$WORK_DIR/src/Wrap4Witness.lean"
cp "$here/Wrap4WitnessAudit.lean" "$WORK_DIR/src/Wrap4WitnessAudit.lean"
cp "$here/Rel2RelBrowserV4.lean" "$WORK_DIR/src/Rel2RelBrowserV4.lean"
cp "$here/Wrap4Audit.lean" "$WORK_DIR/src/Wrap4Audit.lean"

aeneas_lp="$AENEAS_LEAN/.lake/build/lib/lean"
for p in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d $p ]] && aeneas_lp="$aeneas_lp:$p"
done

lp_base="$WORK_DIR/lib:$PIN5_BASE/lib:$MAIN/lib:$BCHLINK_LIB:$aeneas_lp"
lp_vref="$WORK_DIR/lib:$VREF/lib:$PIN5_BASE/lib:$MAIN/lib:$BCHLINK_LIB:$aeneas_lp"
lp_priv="$WORK_DIR/lib:$CP4_DIR/proof4/lib:$CP4_DIR/proof3/lib:$CP4_DIR/proof/lib:$CP4_DIR/local/lib:$CP4_DIR/client/lib:$COUPLING15/join/lib:$COUPLING15/bal/lib:$PIN5_BASE/lib:$MAIN/lib:$BCHLINK_LIB:$aeneas_lp"

"$LEAN_BIN" --version | grep -F 'version 4.36.0-rc2,'
printf "target\texit\twall_s\tpeak_rss_kib\tswaps\tsha256\n" > "$WORK_DIR/runs.tsv"

compile_one() {
  local lp=$1
  local m=$2
  local sha
  sha=$(sha256sum "$WORK_DIR/src/$m.lean" | awk '{print $1}')
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "$m\t%x\t%e\t%M\t%W\t$sha" -o "$WORK_DIR/logs/$(basename "$m").time" \
    env LEAN_PATH="$lp" "$LEAN_BIN" -j1 -M7000 -DElab.async=false -DmaxErrors=100 \
      -R "$WORK_DIR/src" -o "$WORK_DIR/lib/$m.olean" "$WORK_DIR/src/$m.lean" \
    >"$WORK_DIR/logs/$(basename "$m").log" 2>&1 || { echo "FAILED $m"; tail -n 80 "$WORK_DIR/logs/$(basename "$m").log"; exit 1; }
  cat "$WORK_DIR/logs/$(basename "$m").time" | tee -a "$WORK_DIR/runs.tsv"
  if grep -E 'sorryAx|uses .sorry.|: error:' "$WORK_DIR/logs/$(basename "$m").log"; then
    echo "Unexpected sorry or error in $m" >&2
    exit 1
  fi
}

# 1. Base AspisV2Wrap4 modules + shared Wrap4Predicate
for m in AspisV2Wrap4/TypesExternal AspisV2Wrap4/Types AspisV2Wrap4/FunsExternal AspisV2Wrap4/Funs Wrap4Predicate; do
  compile_one "$lp_base" "$m"
done

# 2. Real-proof completeness witness track (iff.TopIff + iff.AcceptingFixture, V2-PIN-5 ae8c6915)
for m in Wrap4Witness Wrap4WitnessAudit; do
  compile_one "$lp_vref" "$m"
done

# 3. Entry-path specs, extended Wrap4 glue, and unified live-oracle + full-AS2REL01 privacy track
for m in Wrap4Step4 Rel2RelBrowserV4 Wrap4Audit; do
  compile_one "$lp_priv" "$m"
done

cat "$WORK_DIR/logs/Wrap4WitnessAudit.log" "$WORK_DIR/logs/Wrap4Audit.log" > "$WORK_DIR/axioms.txt"
echo "=== AspisV2Wrap4 + Wrap4Predicate + Wrap4Witness + Wrap4Step4 + Rel2RelBrowserV4 + Audits OK ==="
