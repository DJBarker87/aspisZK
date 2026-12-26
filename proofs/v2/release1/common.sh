# Sourced by replay.sh and every step.  Variables (all set by the caller except those derived here):
#   REPO     clean git checkout of the revision under replay
#   RAW      directory holding the three raw translation directories AspisV2, AspisV2Prover, AspisV2Pool
#   WORK     fresh empty work directory (every object directory is created below it)
#   BCHLINK_LIB, AENEAS_LEAN, LEAN_BIN_DIR   pinned toolchain and dependency packages (read only)
#   CONE_WORKERS  concurrent Lean processes (default 2, at most 3); each is -j1 in its own capped scope
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
: "${REPO:?}" "${RAW:?}" "${WORK:?}" "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"
export REPO RAW WORK BCHLINK_LIB AENEAS_LEAN LEAN_BIN_DIR
export V2="$REPO/proofs/v2"
export CONE_WORKERS="${CONE_WORKERS:-2}"
export PATH="$LEAN_BIN_DIR:$PATH"
export PIN5_BASE="$WORK/pin5_base"
export MAIN="$WORK/main"
export VREF="$WORK/vref"
export COUPLING15="$WORK/c15"
export UNIFY_REV="$(git -C "$REPO" rev-parse HEAD)"
# search-path tail shared by every package: BCHLink, Aeneas and its packages (Mathlib and friends)
LP_TAIL="$BCHLINK_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for p in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do LP_TAIL="$LP_TAIL:$p"; done
export LP_TAIL
