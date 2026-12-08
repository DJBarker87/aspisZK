#!/usr/bin/env bash
# Pool F2 empirical differential fidelity suite (NOT a proof).
# Compares a compiled Pool SBF ELF (in LiteSVM) against an unedited byte copy of the
# Aeneas-translated Lean model (proofs/extracted/pool-v2-notes/src/AspisX2/{Types,Funs}.lean)
# across 382 inputs (12 CPI boundary units + 315 R3A full + 27 R3A extension + 28 v2 cases)
# plus 2 planted-fault negative controls.
#
# Usage:
#   bash build/proofs/fidelity/pool/run.sh <pool.so> [work-dir]
#
# Key environment variables (see README.md for full details):
#   F2_AENEAS_LEAN_DIR  Path to built Aeneas backends/lean directory (required unless F2_RUN_BIN is set)
#   F2_LEAN_TOOLCHAIN   Path to Lean 4.36.0-rc2 toolchain (default: ~/.elan/toolchains/leanprover--lean4---v4.36.0-rc2)
#   F2_OBJ_CLOSURE      Optional precompiled Aeneas closure .o directory (built automatically if omitted)
#   F2_RUN_BIN          Optional prebuilt f2run executable (built automatically from tree if omitted)
#   F2_VERIFIER_ELF     Optional test verifier ELF (default IDs [0x41;32]/[0x44;32]; built via cargo-build-sbf if omitted)
#   F2_NOOP_ELF         Path to spl_noop.so (required; SHA-256 79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9)
#   F2_PROOF_CACHE      Directory for the 4 cached stage-2 STARK proofs (auto-generated if empty/absent)
#   F2_CARGO            Cargo command (default: "cargo" or "cargo +1.94.1" if rustup 1.94.1 exists)
#   F2_CARGO_TARGET_DIR Optional Cargo target directory for replay binaries
#   F2_OFFLINE          Set to 1 to pass --offline to cargo
set -euo pipefail
[ -d "$HOME/.cargo/bin" ] && export PATH="$HOME/.cargo/bin:$PATH"

POOL_ELF="${1:?usage: run.sh <pool.so> [work-dir]}"
POOL_ELF=$(cd "$(dirname "$POOL_ELF")" && pwd)/$(basename "$POOL_ELF")
[ -f "$POOL_ELF" ] || { echo "ERROR: Pool ELF not found: $POOL_ELF" >&2; exit 2; }

SUITE_DIR=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$SUITE_DIR/../../../.." && pwd)
RAW_ASPIS="$ROOT/proofs/extracted/pool-v2-notes/src/AspisX2"
[ -f "$RAW_ASPIS/Funs.lean" ] || { echo "ERROR: Raw emission not found: $RAW_ASPIS" >&2; exit 2; }

WORK="${2:-$ROOT/target/f2-pool-run-$(date -u +%Y%m%dT%H%M%SZ)-$$}"
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)

NOOP_ELF="${F2_NOOP_ELF:-}"
if [ -z "$NOOP_ELF" ] || [ ! -f "$NOOP_ELF" ]; then
  echo "ERROR: F2_NOOP_ELF must point to spl_noop.so (SHA-256 79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9)." >&2
  echo "Fetch with: solana program dump noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV spl_noop.so --url devnet" >&2
  exit 2
fi

POOL_SHA=$(sha256sum "$POOL_ELF" | awk '{print $1}')
POOL_BYTES=$(stat -c %s "$POOL_ELF" 2>/dev/null || wc -c < "$POOL_ELF")
FUNS_SHA=$(sha256sum "$RAW_ASPIS/Funs.lean" | awk '{print $1}')
TYPES_SHA=$(sha256sum "$RAW_ASPIS/Types.lean" | awk '{print $1}')
echo "=== Pool F2 Empirical Differential Fidelity Suite (NOT a proof) ==="
echo "Pool ELF:   $POOL_ELF ($POOL_BYTES B, sha256=$POOL_SHA)"
echo "AspisX2:    Funs=$FUNS_SHA Types=$TYPES_SHA"
echo "Work dir:   $WORK"

# 1. Verifier ELF (default test IDs [0x41;32] / [0x44;32])
VERIFIER_ELF="${F2_VERIFIER_ELF:-}"
if [ -z "$VERIFIER_ELF" ]; then
  SBF="${CARGO_BUILD_SBF:-cargo-build-sbf}"
  VERIF_OUT="$WORK/verifier-sbf"
  mkdir -p "$VERIF_OUT"
  echo "[1/6] Building test verifier ELF (default test IDs) with $SBF..."
  (cd "$ROOT" && env -u ASPIS_R1_POOL_PROGRAM_ID -u ASPIS_R1_REGISTRY_PROGRAM_ID \
    "$SBF" --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$VERIF_OUT" --features aspis ${SBF_FLAGS:-} -- --locked)
  VERIFIER_ELF="$VERIF_OUT/aspis_r1_cost_probe_program.so"
fi
[ -f "$VERIFIER_ELF" ] || { echo "ERROR: Verifier ELF not found: $VERIFIER_ELF" >&2; exit 2; }
export F2_VERIFIER_ELF="$VERIFIER_ELF"

# 2. Build the 3 release LiteSVM replay binaries from the tree using the pinned r1-cost-probe Cargo.lock
echo "[2/6] Building release LiteSVM replay tools (f2_pool_replay, f2_boundary_unit, f2_v2_replay)..."
STAGE="$WORK/replay-stage"
CRATE="$STAGE/build/proofs/emission/r1-cost-probe"
mkdir -p "$CRATE"
ln -sfn "$ROOT/Cargo.toml" "$STAGE/Cargo.toml"
ln -sfn "$ROOT/Cargo.lock" "$STAGE/Cargo.lock"
ln -sfn "$ROOT/crates" "$STAGE/crates"
ln -sfn "$ROOT/programs" "$STAGE/programs"
cp "$ROOT/build/proofs/emission/r1-cost-probe/Cargo.toml" "$CRATE/Cargo.toml"
cp "$ROOT/build/proofs/emission/r1-cost-probe/Cargo.lock" "$CRATE/Cargo.lock"
cp -a "$ROOT/build/proofs/emission/r1-cost-probe/src" "$CRATE/src"
cp "$SUITE_DIR/tools/f2_pool_replay.rs" "$CRATE/src/bin/"
cp "$SUITE_DIR/tools/f2_boundary_unit.rs" "$CRATE/src/bin/"
cp "$SUITE_DIR/tools/f2_v2_replay.rs" "$CRATE/src/bin/"

CARGO_CMD=()
if [ -n "${F2_CARGO:-}" ]; then
  read -r -a CARGO_CMD <<< "$F2_CARGO"
elif command -v rustup >/dev/null 2>&1 && rustup toolchain list 2>/dev/null | grep -q '^1\.94\.1'; then
  CARGO_CMD=(cargo +1.94.1)
else
  CARGO_CMD=(cargo)
fi
CARGO_EXTRA=()
[ "${F2_OFFLINE:-0}" = "1" ] && CARGO_EXTRA+=(--offline)
REPLAY_TARGET="${F2_CARGO_TARGET_DIR:-$WORK/replay-target}"
CARGO_TARGET_DIR="$REPLAY_TARGET" "${CARGO_CMD[@]}" build --release --locked "${CARGO_EXTRA[@]}" \
  --manifest-path "$CRATE/Cargo.toml" --features r1p-check \
  --bin f2_pool_replay --bin f2_boundary_unit --bin f2_v2_replay

BIN_POOL="$REPLAY_TARGET/release/f2_pool_replay"
BIN_UNIT="$REPLAY_TARGET/release/f2_boundary_unit"
BIN_V2="$REPLAY_TARGET/release/f2_v2_replay"

# 3. Build Lean fidelity executable (f2run) from unedited AspisX2 + suite lean/ sources
if [ -n "${F2_RUN_BIN:-}" ] && [ -x "${F2_RUN_BIN}" ]; then
  F2RUN="$F2_RUN_BIN"
  echo "[3/6] Using prebuilt Lean runner: $F2RUN"
else
  echo "[3/6] Compiling Lean runner (f2run) from unedited AspisX2 + build/proofs/fidelity/pool/lean..."
  LEAN_BUILD="$WORK/lean-build"
  bash "$SUITE_DIR/bin/f2_compile.sh" "$SUITE_DIR/lean" "$RAW_ASPIS" "$LEAN_BUILD"
  OBJ_CLOSURE="${F2_OBJ_CLOSURE:-}"
  if [ -z "$OBJ_CLOSURE" ]; then
    OBJ_CLOSURE="$WORK/obj-closure"
    python3 "$SUITE_DIR/bin/f2_closure.py" Aeneas > "$WORK/closure-Aeneas.tsv"
    bash "$SUITE_DIR/bin/f2_cobj.sh" "$WORK/closure-Aeneas.tsv" "$OBJ_CLOSURE"
  fi
  F2RUN="$LEAN_BUILD/f2run"
  bash "$SUITE_DIR/bin/f2_link.sh" "$LEAN_BUILD" "$OBJ_CLOSURE" "$F2RUN" 2
fi

# 4. Replay all 382 inputs against <pool.so> in LiteSVM
echo "[4/6] Replaying 382 inputs against $POOL_ELF in LiteSVM..."
PROOF_CACHE="${F2_PROOF_CACHE:-$WORK/proof-cache}"
mkdir -p "$WORK/fx/unit" "$WORK/fx/full" "$WORK/fx/extension" "$WORK/fx/v2" "$PROOF_CACHE"

"$BIN_UNIT" "$WORK/fx/unit" "$SUITE_DIR/specs/unit/"*.unit.json > "$WORK/replay-unit.log" 2>&1
"$BIN_POOL" "$POOL_ELF" "$WORK/fx/full" \
  "$SUITE_DIR/specs/full/gen/"*.spec.json \
  "$SUITE_DIR/specs/full/fix/"*.spec.json \
  "$SUITE_DIR/specs/full/extra/"*.spec.json \
  "$SUITE_DIR/specs/full/worst/"*.spec.json \
  "$SUITE_DIR/specs/full/seq/"*.spec.json > "$WORK/replay-full.log" 2>&1
"$BIN_POOL" "$POOL_ELF" "$WORK/fx/extension" \
  "$SUITE_DIR/specs/extension/"*.spec.json > "$WORK/replay-ext.log" 2>&1
"$BIN_V2" "$POOL_ELF" "$VERIFIER_ELF" "$NOOP_ELF" "$PROOF_CACHE" "$WORK/fx/v2" > "$WORK/replay-v2.log" 2>&1

# 5. Run Lean runner (f2run) and compare all 382 inputs
echo "[5/6] Running Lean model (f2run) and comparing all 382 inputs..."
rc_all=0
bash "$SUITE_DIR/bin/f2_unit_run.sh" "$F2RUN" "$WORK/fx/unit" "$WORK/run/unit" || rc_all=1

FULL_NAMES=$(ls "$WORK/fx/full/"*.fixture | xargs -n1 basename -s .fixture | sort | paste -sd,)
bash "$SUITE_DIR/bin/f2_run.sh" "$F2RUN" "$WORK/fx/full" "$WORK/run/full" "$FULL_NAMES" || rc_all=1

EXT_NAMES=$(ls "$WORK/fx/extension/"*.fixture | xargs -n1 basename -s .fixture | sort | paste -sd,)
bash "$SUITE_DIR/bin/f2_run.sh" "$F2RUN" "$WORK/fx/extension" "$WORK/run/extension" "$EXT_NAMES" || rc_all=1

V2_NAMES=$(paste -sd, "$SUITE_DIR/specs/v2-cases.txt")
bash "$SUITE_DIR/bin/f2_run.sh" "$F2RUN" "$WORK/fx/v2" "$WORK/run/v2" "$V2_NAMES" || rc_all=1

# 6. Run the 2 planted-fault negative controls
echo "[6/6] Running 2 planted-fault negative controls..."
rc_plants=0
python3 "$SUITE_DIR/bin/f2_plants.py" "$F2RUN" "$WORK/fx/v2" "$WORK/plants" > "$WORK/plants.log" 2>&1 || rc_plants=1

# Print summary table
python3 - "$WORK" "$POOL_SHA" "$POOL_BYTES" "$rc_plants" <<'PY'
import pathlib, sys

work = pathlib.Path(sys.argv[1])
pool_sha, pool_bytes, rc_plants = sys.argv[2], sys.argv[3], int(sys.argv[4])

def count_cmp(path):
    lines = [l for l in path.read_text(encoding="utf-8").splitlines() if l and not l.startswith("  ")]
    ok = sum(1 for l in lines if "IDENTICAL" in l)
    bad = sum(1 for l in lines if "DIFFERENT" in l)
    return ok + bad, ok, bad

rows = [
    ("R3A CPI boundary units", *count_cmp(work / "run/unit/compare.txt")),
    ("R3A full Pool fixtures", *count_cmp(work / "run/full/compare.txt")),
    ("R3A extension fixtures", *count_cmp(work / "run/extension/compare.txt")),
    ("v2 carrier & stage-2 cases", *count_cmp(work / "run/v2/compare.txt")),
]
tot_n = sum(r[1] for r in rows)
tot_ok = sum(r[2] for r in rows)
tot_bad = sum(r[3] for r in rows)

plant_lines = [l for l in (work / "plants.log").read_text(encoding="utf-8").splitlines() if "DIFFERENT" in l]
plants_ok = len(plant_lines)

print("")
print(f"Pool ELF: sha256={pool_sha} ({pool_bytes} B)")
print("| Input Class | Count | Agree | Disagree |")
print("|---|---:|---:|---:|")
for label, n, ok, bad in rows:
    print(f"| {label} | {n} | {ok} | {bad} |")
print(f"| **TOTAL (empirical differential test, NOT a proof)** | **{tot_n}** | **{tot_ok}** | **{tot_bad}** |")
print(f"| Planted-fault controls detected (expected 2/2 DIFFERENT) | 2 | {plants_ok} | {2 - plants_ok} |")
print("")
if tot_bad > 0:
    print("DISAGREEMENTS:")
    for sub in ("unit", "full", "extension", "v2"):
        p = work / "run" / sub / "compare.txt"
        for l in p.read_text(encoding="utf-8").splitlines():
            if "DIFFERENT" in l or l.startswith("  "):
                print(f"  [{sub}] {l}")
    sys.exit(1)
if plants_ok != 2 or rc_plants != 0:
    print("ERROR: planted-fault controls failed!")
    print((work / "plants.log").read_text(encoding="utf-8"))
    sys.exit(1)
if tot_n != 382 or tot_ok != 382:
    print(f"ERROR: expected 382/382 inputs, got {tot_ok}/{tot_n}")
    sys.exit(1)
print(f"PASS: {tot_ok}/{tot_n} IDENTICAL, 0 disagreements, 2/2 planted faults detected.")
PY
exit "$rc_all"
