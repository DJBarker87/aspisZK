#!/usr/bin/env bash
# Reproducible V2-PIN-5 Lean check for docs/v2-128/funds12.
# Run on BUILD_HOST inside a fresh workspace with read-only PIN-5 caches.
# Never writes into any other workspace's lib/ directory.
# WARNING: VREF_PIN5/lib MUST contain V2-PIN-5 (323ccaad) rev/*.olean and precede
# BCH_LIB on LEAN_PATH; NEVER pick up pre-V2-PIN-5 rev/*.olean from the older
# bchlink cache directory.
set -euo pipefail

REPO_ROOT="${REPO_ROOT:-$(cd "$(dirname "$0")/../../.." && pwd)}"
WORK_DIR="${WORK_DIR:?Set WORK_DIR to a fresh scratch directory}"
BASE_PIN5="${BASE_PIN5:?Set BASE_PIN5 to verified PIN-5 base cache (Funs 323ccaad / 6dd16b61)}"
VREF_PIN5="${VREF_PIN5:?Set VREF_PIN5 to verified PIN-5 verifier refinement cache (Funs 323ccaad)}"
C6_LIB="${C6_LIB:?Set C6_LIB to verified PIN-5 Pool/compose6 cache (Funs 5b6689ea)}"
COMPOSE_LIB="${COMPOSE_LIB:-}"
COMPOSE4_LIB="${COMPOSE4_LIB:-}"
COMPOSE5_LIB="${COMPOSE5_LIB:-}"
FUNDS11_LIB="${FUNDS11_LIB:-}"
POOL_RAW="${POOL_RAW:-}"
VERIFIER_RAW="${VERIFIER_RAW:-}"
BCH_LIB="${BCH_LIB:?Set BCH_LIB to BCHLink/Proximity cache}"
AENEAS_BACKEND="${AENEAS_BACKEND:?Set AENEAS_BACKEND to aeneas/backends/lean directory}"
LEAN_BIN="${LEAN_BIN:-lake env lean}"
MEM_HIGH="${MEM_HIGH:-6G}"
MEM_MAX="${MEM_MAX:-8G}"

bash "$REPO_ROOT/docs/v2-128/pin_check5.sh" "$REPO_ROOT"

mkdir -p "$WORK_DIR/src/funds12" "$WORK_DIR/lib/funds12" "$WORK_DIR/logs/funds12"
cp "$REPO_ROOT/docs/v2-128/funds12/"*.lean "$WORK_DIR/src/funds12/"

cat > "$WORK_DIR/lakefile.toml" <<'EOF'
name = "funds12"
defaultTargets = []
EOF

export LEAN_PATH="$WORK_DIR/lib:${FUNDS11_LIB:+$FUNDS11_LIB:}${COMPOSE5_LIB:+$COMPOSE5_LIB:}${COMPOSE4_LIB:+$COMPOSE4_LIB:}${COMPOSE_LIB:+$COMPOSE_LIB:}$C6_LIB:$VREF_PIN5/lib:$BASE_PIN5/lib:$BCH_LIB:$AENEAS_BACKEND/.lake/build/lib/lean"
for pkg in "$AENEAS_BACKEND"/.lake/packages/*/.lake/build/lib/lean; do
  [ -d "$pkg" ] && LEAN_PATH="$LEAN_PATH:$pkg"
done

scope=(systemd-run --user --scope -q -p "MemoryHigh=$MEM_HIGH" -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0)

stage_base_sources() {
  mkdir -p "$WORK_DIR/src/AspisV2" "$WORK_DIR/src/funds" "$WORK_DIR/src/model/Bridge" "$WORK_DIR/src/Priv3"
  for rel in \
    AspisV2/Funs.lean AspisV2/Types.lean AspisV2/FunsExternal.lean AspisV2/TypesExternal.lean \
    funds/DoubleSpend.lean model/Bridge/Batch.lean Priv3/Premises.lean Priv3/Core.lean; do
    if [ ! -f "$WORK_DIR/src/$rel" ]; then
      cp "$BASE_PIN5/src/$rel" "$WORK_DIR/src/$rel"
    fi
  done
}

cd "$WORK_DIR"
if [ -z "$COMPOSE_LIB" ]; then
  : "${POOL_RAW:?Set POOL_RAW to raw PIN-5 AspisV2Pool emission dir when COMPOSE_LIB is unset}"
  : "${VERIFIER_RAW:?Set VERIFIER_RAW to raw PIN-5 AspisV2 emission dir when COMPOSE_LIB is unset}"
  mkdir -p "$WORK_DIR/src/compose" "$WORK_DIR/lib/compose" "$WORK_DIR/logs/compose"
  stage_base_sources
  python3 -B "$REPO_ROOT/docs/v2-128/compose/stage_funds10.py" \
    "$WORK_DIR/src" "$POOL_RAW" "$VERIFIER_RAW"
  python3 -B "$REPO_ROOT/docs/v2-128/compose/interfaces.py" "$WORK_DIR/src"
  for cm in Batch SoundPerProof DispatchFacts RefinementInterfaces Adapter Replay Machine Games Live Experiment Security Inventory Blocks; do
    if [ ! -f "lib/compose/$cm.olean" ]; then
      "${scope[@]}" $LEAN_BIN -j1 -M7000 -DElab.async=false -R "$WORK_DIR/src" \
        -o "lib/compose/$cm.olean" "src/compose/$cm.lean" >"logs/compose/$cm.log" 2>&1
    fi
  done
fi

if [ -z "$COMPOSE4_LIB" ]; then
  mkdir -p "$WORK_DIR/src/compose4" "$WORK_DIR/lib/compose4" "$WORK_DIR/logs/compose4"
  if [ ! -f "$WORK_DIR/src/f10/Bytes.lean" ]; then
    : "${POOL_RAW:?Set POOL_RAW to raw PIN-5 AspisV2Pool emission dir when COMPOSE4_LIB is unset}"
    : "${VERIFIER_RAW:?Set VERIFIER_RAW to raw PIN-5 AspisV2 emission dir when COMPOSE4_LIB is unset}"
    stage_base_sources
    python3 -B "$REPO_ROOT/docs/v2-128/compose/stage_funds10.py" \
      "$WORK_DIR/src" "$POOL_RAW" "$VERIFIER_RAW"
  fi
  python3 -B "$REPO_ROOT/docs/v2-128/compose4/stage.py" "$WORK_DIR/src"
  for cm in ReturnLength Dispatch PoolData Writes Plans Custody Entry Encode Digests Terminal Tag Handler Bridge Tape Data Caller FinalWrites Isolation Valid Serial Sample Settlement Step Joint Recorded SoundProbe; do
    if [ ! -f "lib/compose4/$cm.olean" ]; then
      "${scope[@]}" $LEAN_BIN -j1 -M7000 -DElab.async=false -R "$WORK_DIR/src" \
        -o "lib/compose4/$cm.olean" "src/compose4/$cm.lean" >"logs/compose4/$cm.log" 2>&1
    fi
  done
fi

if [ -z "$COMPOSE5_LIB" ]; then
  mkdir -p "$WORK_DIR/src/compose5" "$WORK_DIR/lib/compose5" "$WORK_DIR/logs/compose5"
  if [ ! -f "$WORK_DIR/src/compose4/PoolData.lean" ]; then
    python3 -B "$REPO_ROOT/docs/v2-128/compose4/stage.py" "$WORK_DIR/src"
  fi
  python3 -B "$REPO_ROOT/docs/v2-128/compose5/generate.py" "$WORK_DIR/src"
  cp "$REPO_ROOT/docs/v2-128/compose5/"*.lean "$WORK_DIR/src/compose5/"
  for cm in Zero Options Parse Images Five Delta Snapshot Accounts Trial Joint Frozen Legs States Signed Payer Cpi Buffer Return Binding Forward Guards Request Range Slices Adapter Concrete Identity Read ProofAccounts Unique Page Instance Mint Plan Custody Creation Marker Sysvar Delivery Carrier Decode Words Unused Header Pack Seed DataChecks Statement Registry Invocation Isolation Withdrawal; do
    if [ ! -f "lib/compose5/$cm.olean" ]; then
      "${scope[@]}" $LEAN_BIN -j1 -M7000 -DElab.async=false -R "$WORK_DIR/src" \
        -o "lib/compose5/$cm.olean" "src/compose5/$cm.lean" >"logs/compose5/$cm.log" 2>&1
    fi
  done
fi

if [ -z "$FUNDS11_LIB" ]; then
  mkdir -p "$WORK_DIR/src/funds11" "$WORK_DIR/lib/funds11" "$WORK_DIR/logs/funds11"
  cp "$REPO_ROOT/docs/v2-128/funds11/"*.lean "$WORK_DIR/src/funds11/"
  for fm in EmptyRoots24 Poseidon24Ref RuntimeLinks PoolOpsRef OrderedHistory ComposedSoundness NonVacuity; do
    if [ ! -f "lib/funds11/$fm.olean" ]; then
      "${scope[@]}" $LEAN_BIN -j1 -M7000 -DElab.async=false -R "$WORK_DIR/src" \
        -o "lib/funds11/$fm.olean" "src/funds11/$fm.lean" >"logs/funds11/$fm.log" 2>&1
    fi
  done
fi

printf "module\texit\twall_s\tmaxrss_kib\tswaps\tsource_sha256\taxiom_reports\n" > runs.tsv
: > axioms.txt

for m in \
  funds12/CanonicalOffer \
  funds12/CpiContext \
  funds12/VariableRedirect \
  funds12/ComposedSoundness \
  funds12/Isolation \
  funds12/Step3Discharge
do
  sha=$(sha256sum "src/$m.lean" | awk '{print $1}')
  "${scope[@]}" /usr/bin/time -o "logs/$m.time" -f "$m\t%x\t%e\t%M\t%W\t$sha" \
    $LEAN_BIN -j1 -M7000 -DElab.async=false -R "$WORK_DIR/src" -o "lib/$m.olean" "src/$m.lean" >"logs/$m.log" 2>&1
  cnt=$(grep -c "depends on axioms:" "logs/$m.log" || true)
  printf "%s\t%s\n" "$(cat "logs/$m.time")" "$cnt" >> runs.tsv
  printf "=== %s ===\n" "$m" >> axioms.txt
  cat "logs/$m.log" >> axioms.txt
done

echo "All 6 funds12 modules verified."
cat runs.tsv
