#!/usr/bin/env bash
# Focused single-file Lean verification for V2-PIN-10-POOL dispatcher, deposit, custody, expiry,
# and AS2L account/CPI frame ports on BUILD_HOST.
#
# Strict rules:
# - Compiles into a completely fresh object directory ($W/lean-focused/lib).
# - Reuses verified PIN-9 unchanged base packages strictly read-only via LEAN_PATH.
# - Runs each file sequentially (-j1 -M7000 -DElab.async=false) in a capped scope
#   (MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0).
# - Never runs the full 307-module Pool-cone replay (replay_pool_cone.py runs at release).
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

W=$(realpath "$1")
RESUME="${2:-}"
KIT="$W/kit/docs/v2-128"
PIN9_MC="$W/../maincand/lean"
PIN7_OV="$W/../pin7close.jwLze0wL/clean/overlay"
EMIT_CAPSWAP="$W/../poolcap.work/emit-capswap"
AENEAS_LEAN="$HOME/project-offloads/base-20261125/work/aeneas/backends/lean"
LEAN_BIN_DIR="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin"
BCHLINK_LIB=$(realpath "$HOME/project-offloads/v2-smoke.Z4CgcQve/bchlink.zCi22z5M/lib")
export PATH="$LEAN_BIN_DIR:$PATH"

OUT="$W/lean-focused"
if [[ "$RESUME" != "--resume" ]]; then
  rm -rf "$OUT"
fi
mkdir -p "$OUT/src" "$OUT/lib" "$OUT/logs" "$W/evidence"
printf 'name = "pin10pool_focused"\n' > "$OUT/lakefile.toml"

# 1. Stage AspisV2Pool from combined swap+cap emission (51111414 / 6c308b5a) + PIN-7/8/9 externals
mkdir -p "$OUT/src/AspisV2Pool"
cp "$PIN7_OV/AspisV2Pool/TypesExternal.lean" "$OUT/src/AspisV2Pool/"
cp "$EMIT_CAPSWAP/raw/AspisV2Pool/Types.lean" "$OUT/src/AspisV2Pool/"
cp "$PIN7_OV/AspisV2Pool/FunsExternal.lean" "$OUT/src/AspisV2Pool/"
cp "$EMIT_CAPSWAP/raw/AspisV2Pool/Funs.lean" "$OUT/src/AspisV2Pool/"
cp "$PIN7_OV/AspisV2Pool/JointAliases.lean" "$OUT/src/AspisV2Pool/"

# 2. Stage focused Pool-cone sources (exact PIN-7/8/9 sources matching pool_cone_299.tsv)
UNCHANGED_MC=(
  funds2/RuntimeRows24.lean
  funds2/MarkerUniqueness24.lean
  funds2/VaultCustody24.lean
  f10/Canonical.lean
  f10/Adapter.lean
  f10/Writes.lean
  funds5/Handlers.lean
  f10/Custody.lean
  f10/Sequence.lean
  f10/Joint.lean
)
for rel in "${UNCHANGED_MC[@]}"; do
  mkdir -p "$OUT/src/$(dirname "$rel")"
  cp "$PIN9_MC/run/main_cone10/src/$rel" "$OUT/src/$rel"
done
cp "$PIN7_OV/f10/Readback.lean" "$OUT/src/f10/Readback.lean"
cp "$PIN7_OV/f10/Genesis.lean" "$OUT/src/f10/Genesis.lean"

# Unchanged expiry6 modules (prove ASQ2 expiry unaffected by AS2L)
mkdir -p "$OUT/src/expiry6"
cp "$PIN9_MC/run/expiry6/src/PoolExpiry6.lean" "$OUT/src/PoolExpiry6.lean"
cp "$PIN9_MC/run/expiry6/src/SettlementExpiry6.lean" "$OUT/src/SettlementExpiry6.lean"

# Port the 7 compiled dispatcher/deposit/custody modules via port_poolcap_cone.py
PORTED_COMPILED=(
  "f10.Dispatch:f10/Dispatch.lean"
  "funds5.Outer:funds5/Outer.lean"
  "f10.Calls:f10/Calls.lean"
  "f10.Effects:f10/Effects.lean"
  "f10.Links:f10/Links.lean"
  "f10.Processor:f10/Processor.lean"
  "funds11.RuntimeLinks:funds11/RuntimeLinks.lean"
)
for pair in "${PORTED_COMPILED[@]}"; do
  mod="${pair%%:*}"
  rel="${pair##*:}"
  python3 -B "$KIT/pin10pool/port_poolcap_cone.py" "$mod" \
    "$PIN9_MC/run/main_cone10/src/$rel" "$OUT/src/$rel"
done

# Also verify port_poolcap_cone.py anchors on funds11.OrderedHistory (exact PIN-7/8/9 source 5539e3ef) and nkrefine.PoolCodeNK
python3 -B "$KIT/pin10pool/port_poolcap_cone.py" funds11.OrderedHistory \
  "$PIN7_OV/funds11/OrderedHistory.lean" "$OUT/src/funds11/OrderedHistory.lean"
python3 -B "$KIT/pin10pool/port_poolcap_cone.py" nkrefine.PoolCodeNK \
  "$KIT/nkrefine/PoolCodeNK.lean" "$OUT/src/nkrefine/PoolCodeNK.lean"

# Stage new As2lFrame.lean + focused AuditFocused.lean
mkdir -p "$OUT/src/pin10pool"
cp "$KIT/pin10pool/lean/As2lFrame.lean" "$OUT/src/pin10pool/As2lFrame.lean"
cat > "$OUT/src/pin10pool/AuditFocused.lean" <<'EOF'
import f10.Dispatch
import funds5.Outer
import f10.Calls
import f10.Processor
import f10.Sequence
import f10.Joint
import funds11.RuntimeLinks
import SettlementExpiry6
import pin10pool.As2lFrame

#print axioms V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact
#print axioms V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch
#print axioms V2.Funds5.deposit_calls
#print axioms V2.Funds5P.deposit_calls_exact
#print axioms V2.Funds5P.setLimits_calls_exact
#print axioms V2.Funds10.setLimits_effect
#print axioms V2.Funds10.processAtW24_sound
#print axioms V2.Funds10.funds_pin5_w24
#print axioms V2.Funds10.payout_requires_proof_w24
#print axioms V2.Funds10.funds_pin5_w24_joint
#print axioms V2.Funds11.physical_custody_w24
#print axioms V2.Funds11.native_sol_physical_custody_w24
#print axioms V2.Funds11.legacy_spl_physical_custody_w24
#print axioms V2.Expiry6.process_instruction_asq2_not_expired
#print axioms V2.Pin10Pool.As2lFrame.create_or_allocate_pda_copy_cpis
#print axioms V2.Pin10Pool.As2lFrame.as2l_payer_never_vault_and_cpis
#print axioms V2.Pin10Pool.As2lFrame.as2l_limits_disjoint_from_protected_accounts
#print axioms V2.Pin10Pool.As2lFrame.as2l_preserves_protected_accounts
EOF

# 3. Build read-only LEAN_PATH (fresh OUT/lib first, then strictly read-only PIN-9 pure-unchanged packages + Aeneas)
TAIL="$BCHLINK_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for p in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d "$p" ]] && TAIL="$TAIL:$p"
done
REUSE="$PIN9_MC/pin5_base/lib:$PIN9_MC/run/ext10/lib:$PIN9_MC/run/pin5_below10/lib:$PIN9_MC/run/pin5_above10/lib:$PIN9_MC/run/bal10/lib:$PIN9_MC/run/arith10/lib:$PIN9_MC/run/join10/lib:$PIN9_MC/run/vref10/lib"
export LEAN_PATH="$OUT/lib:$REUSE:$TAIL"

TSV="$W/evidence/lean_focused.tsv"
printf 'module\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\n' > "$TSV"

MODS=(
  AspisV2Pool.TypesExternal
  AspisV2Pool.Types
  AspisV2Pool.FunsExternal
  AspisV2Pool.Funs
  AspisV2Pool.JointAliases
  funds2.RuntimeRows24
  funds2.MarkerUniqueness24
  funds2.VaultCustody24
  f10.Canonical
  f10.Adapter
  f10.Dispatch
  f10.Writes
  funds5.Outer
  funds5.Handlers
  f10.Calls
  f10.Readback
  f10.Custody
  f10.Effects
  f10.Genesis
  f10.Links
  f10.Processor
  f10.Sequence
  f10.Joint
  PoolExpiry6
  SettlementExpiry6
  funds11.RuntimeLinks
  pin10pool.As2lFrame
  pin10pool.AuditFocused
)

for mod in "${MODS[@]}"; do
  rel="${mod//./\/}"
  src="src/${rel}.lean"
  obj="lib/${rel}.olean"
  log="$OUT/logs/${rel}.log"
  tm="$OUT/logs/${rel}.time"
  mkdir -p "$(dirname "$OUT/$obj")" "$(dirname "$log")"
  sha=$(sha256sum "$OUT/$src" | awk '{print $1}')
  if [[ "$RESUME" == "--resume" && -f "$OUT/$obj" && -f "$tm" ]] && [[ "$(awk -F'\t' '{print $6}' "$tm" | tail -n 1)" == "$sha" ]] && [[ "$(awk -F'\t' '{print $2}' "$tm" | tail -n 1)" == "0" ]]; then
    row=$(tail -n 1 "$tm")
    printf '%s\n' "$row" >> "$TSV"
    echo "[cached] $row"
    continue
  fi
  set +e
  (cd "$OUT" && systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "$tm" -f "${mod}\t%x\t%e\t%M\t%W\t${sha}" \
    env LEAN_PATH="$LEAN_PATH" lake env lean -j1 -M7000 -DElab.async=false \
    -R src -o "$obj" "$src") >"$log" 2>&1
  rc=$?
  set -e
  row=$(tail -n 1 "$tm")
  printf '%s\n' "$row" >> "$TSV"
  echo "$row"
  if [[ "$rc" -ne 0 ]] || grep -Eq "sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler" "$log"; then
    echo "FAIL $mod rc=$rc"
    head -n 50 "$log"
    exit 1
  fi
done

# 4. Audit printed axioms against the 86-name baseline
cp "$OUT/logs/pin10pool/AuditFocused.log" "$W/evidence/lean_focused_axioms.txt"
python3 -B - "$W/evidence/lean_focused_axioms.txt" "$KIT/auditfix/axioms-pin6.tsv" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
base = {
    ax.strip()
    for l in open(sys.argv[2]).read().splitlines()[1:]
    if l.strip() and "\t" in l
    for ax in l.split("\t", 1)[1].split(",")
    if ax.strip()
}
assert len(base) == 86, f"Expected 86 baseline axioms, got {len(base)}"
seen_thms = 0
bad = set()
union = set()
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    seen_thms += 1
    axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
    for ax in axs:
        union.add(ax)
        if ax not in base:
            bad.add((m.group(1), ax))
assert seen_thms == 18, f"Expected 18 audited theorems, got {seen_thms}"
assert not bad, f"Unexpected axioms outside 86-name baseline: {sorted(bad)}"
print(f"AXIOMS AUDIT OK: {seen_thms} theorems audited, {len(union)} distinct axioms, 0 outside 86-name baseline.")
PY
