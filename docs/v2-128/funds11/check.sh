#!/usr/bin/env bash
# Reproducible V2-PIN-5 Lean check for docs/v2-128/funds11.
# Run on BUILD_HOST inside a fresh workspace with read-only PIN-5 caches.
# Never writes into any other workspace's lib/ directory.
set -euo pipefail

REPO_ROOT="${REPO_ROOT:-$(cd "$(dirname "$0")/../../.." && pwd)}"
WORK_DIR="${WORK_DIR:?Set WORK_DIR to a fresh scratch directory}"
BASE_PIN5="${BASE_PIN5:?Set BASE_PIN5 to verified PIN-5 base cache (Funs 323ccaad / 6dd16b61)}"
VREF_PIN5="${VREF_PIN5:?Set VREF_PIN5 to verified PIN-5 verifier refinement cache (Funs 323ccaad)}"
C6_LIB="${C6_LIB:?Set C6_LIB to verified PIN-5 Pool/compose6 cache (Funs 5b6689ea)}"
COMPOSE_LIB="${COMPOSE_LIB:-}"
BCH_LIB="${BCH_LIB:?Set BCH_LIB to BCHLink/Proximity cache}"
AENEAS_BACKEND="${AENEAS_BACKEND:?Set AENEAS_BACKEND to aeneas/backends/lean directory}"
MEM_HIGH="${MEM_HIGH:-6G}"
MEM_MAX="${MEM_MAX:-8G}"

bash "$REPO_ROOT/docs/v2-128/pin_check5.sh" "$REPO_ROOT"

mkdir -p "$WORK_DIR/src/funds11" "$WORK_DIR/lib/funds11" "$WORK_DIR/logs/funds11"
cp "$REPO_ROOT/docs/v2-128/funds11/"*.lean "$WORK_DIR/src/funds11/"

cat > "$WORK_DIR/lakefile.toml" <<'EOF'
name = "funds11"
defaultTargets = []
EOF

export LEAN_PATH="$WORK_DIR/lib:${COMPOSE_LIB:+$COMPOSE_LIB:}$C6_LIB:$VREF_PIN5/lib:$BASE_PIN5/lib:$BCH_LIB:$AENEAS_BACKEND/.lake/build/lib/lean"
for pkg in "$AENEAS_BACKEND"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done

scope=(systemd-run --user --scope -q -p "MemoryHigh=$MEM_HIGH" -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0)

cd "$WORK_DIR"
if [ -z "$COMPOSE_LIB" ]; then
  mkdir -p "$WORK_DIR/src/compose" "$WORK_DIR/lib/compose" "$WORK_DIR/logs/compose"
  python3 "$REPO_ROOT/docs/v2-128/compose/stage_funds10.py" "$REPO_ROOT" "$WORK_DIR/src"
  python3 "$REPO_ROOT/docs/v2-128/compose/interfaces.py" "$REPO_ROOT" "$WORK_DIR/src/compose"
  for cm in Batch SoundPerProof DispatchFacts RefinementInterfaces Adapter Replay Machine Games Live Experiment Security Inventory; do
    "${scope[@]}" lake env lean -j1 -M7000 -DElab.async=false \
      -o "lib/compose/$cm.olean" "src/compose/$cm.lean" >"logs/compose/$cm.log" 2>&1
  done
fi
printf "module\texit\twall_s\tmaxrss_kib\tswaps\tsource_sha256\taxiom_reports\n" > runs.tsv
: > axioms.txt

for m in \
  funds11/RuntimeLinks \
  funds11/OrderedHistory \
  funds11/ComposedSoundness \
  funds11/NonVacuity \
  funds11/Isolation
do
  sha=$(sha256sum "src/$m.lean" | awk '{print $1}')
  "${scope[@]}" /usr/bin/time -o "logs/$m.time" -f "$m\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -o "lib/$m.olean" "src/$m.lean" >"logs/$m.log" 2>&1
  cnt=$(grep -c "depends on axioms:" "logs/$m.log" || true)
  printf "%s\t%s\n" "$(cat "logs/$m.time")" "$cnt" >> runs.tsv
  printf "=== %s ===\n" "$m" >> axioms.txt
  cat "logs/$m.log" >> axioms.txt
done

echo "All 5 funds11 modules verified."
cat runs.tsv
