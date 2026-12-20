#!/usr/bin/env bash
# Clean-room single-file capped replay of all docs/v2-128/model/* modules on BUILD_HOST.
# Usage:
#   BUILD_USER=<user> BUILD_HOST=<host> BUILD_ROOT=<remote_base> WORK_DIR=<remote_work> \
#     AENEAS_LEAN=<remote_aeneas_lean> LEAN_BIN=<remote_lean_bin> \
#     bash docs/v2-128/model/check_model.sh
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
MODEL_DIR="${REPO_ROOT}/docs/v2-128/model"

: "${BUILD_USER:?Set BUILD_USER}"
: "${BUILD_HOST:?Set BUILD_HOST}"
: "${BUILD_ROOT:?Set BUILD_ROOT (remote directory containing pinned V2 lib trees)}"
: "${WORK_DIR:?Set WORK_DIR (remote scratch workspace for model)}"
: "${AENEAS_LEAN:?Set AENEAS_LEAN (remote Aeneas lean backend directory)}"
: "${LEAN_BIN:?Set LEAN_BIN (remote Lean 4.36.0-rc2 binary)}"

MEM_HIGH="${MEM_HIGH:-6G}"
MEM_MAX="${MEM_MAX:-8G}"
LEAN_MEM_MB="${LEAN_MEM_MB:-7000}"
SSH_OPTS=(-o ServerAliveInterval=30 -o ServerAliveCountMax=30)

MODULES=(
  SpendRelation
  NoDuplicateNotes
  Pin3Witness
  Hypotheses
  V2Model
  Bounds
  NonVacuity
)

echo "=== 1. Verifying V2-PIN-2 / V2-PIN-1 pins, exact grid, and replay manifest locally ==="
env -u AENEAS_LEAN bash "${REPO_ROOT}/docs/v2-128/pin_check2.sh" "${REPO_ROOT}"
env -u AENEAS_LEAN bash "${REPO_ROOT}/docs/v2-128/pin_check.sh" "${REPO_ROOT}"
python3 -B "${MODEL_DIR}/evaluate.py" --check
python3 -B "${REPO_ROOT}/docs/v2-128/replay/build_manifest.py" --check
bash "${REPO_ROOT}/docs/v2-128/replay/verify-v2.sh" /tmp/unused --check-only

echo "=== 2. Uploading docs/v2-128/model/*.lean to BUILD_USER@BUILD_HOST ==="
ssh "${SSH_OPTS[@]}" "${BUILD_USER}@${BUILD_HOST}" "mkdir -p '${WORK_DIR}/src/model' '${WORK_DIR}/lib/model'"
scp "${SSH_OPTS[@]}" "${MODEL_DIR}"/*.lean \
  "${BUILD_USER}@${BUILD_HOST}:${WORK_DIR}/src/model/"

echo "=== 3. Running clean-room capped single-file compiles on BUILD_HOST ==="
TMP_LOG="$(mktemp)"
trap 'rm -f "${TMP_LOG}"' EXIT

ssh "${SSH_OPTS[@]}" "${BUILD_USER}@${BUILD_HOST}" bash -s \
  "${BUILD_ROOT}" "${WORK_DIR}" "${AENEAS_LEAN}" "${LEAN_BIN}" "${MEM_HIGH}" "${MEM_MAX}" "${LEAN_MEM_MB}" \
  "${MODULES[@]}" <<'REMOTE' | tee "${TMP_LOG}"
set -euo pipefail
B="$1"; W="$2"; AENEAS_LEAN="$3"; LEAN_BIN="$4"; MEM_HIGH="$5"; MEM_MAX="$6"; LEAN_MEM_MB="$7"
shift 7
MODULES=("$@")

rm -rf "${W}/lib/model"
mkdir -p "${W}/lib/model"

LP="${W}/lib:${B}/prefixref-audit-20261220/build-campaign:${B}/redirecttidy-20261220/focused-redirect2:${B}/redirecttidy-20261220/focused-redirect:${B}/bchlink.zCi22z5M/lib:${B}/fwd8-resume.4kWS0ay6/lib:${B}/xcost-20261219/lib:${B}/xcost2-20261220/lib:${B}/zk436-20261220/lib:${B}/cost3fix-20261220/lib:${B}/xcost3-20261220/lib:${B}/xcost2ref-20261220/lib:${B}/v2-funds-20261219/funds-lean/lib:${B}/port436-work/lib:${AENEAS_LEAN}/.lake/build/lib/lean"
for pkg in "${AENEAS_LEAN}"/.lake/packages/*; do
  [ -d "${pkg}/.lake/build/lib/lean" ] && LP="${LP}:${pkg}/.lake/build/lib/lean"
done

for MOD in "${MODULES[@]}"; do
  SRC_SHA="$(sha256sum "${W}/src/model/${MOD}.lean" | awk '{print $1}')"
  echo "=== TARGET model.${MOD} sha256=${SRC_SHA} ==="
  systemd-run --user --scope -q \
    -p "MemoryHigh=${MEM_HIGH}" -p "MemoryMax=${MEM_MAX}" -p MemorySwapMax=0 \
    env LEAN_PATH="${LP}" /usr/bin/time -f "STATS\tmodel.${MOD}\t%x\t%e\t%M\t%W\t${SRC_SHA}" \
    "${LEAN_BIN}" -j1 "-M${LEAN_MEM_MB}" -DElab.async=false \
    -R "${W}/src" -o "${W}/lib/model/${MOD}.olean" "${W}/src/model/${MOD}.lean" 2>&1
done
REMOTE

if grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|warning:|error:" "${TMP_LOG}"; then
  echo "ERROR: clean-room replay emitted forbidden axiom, warning, or error" >&2
  grep -nE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|warning:|error:" "${TMP_LOG}" >&2
  exit 1
fi

REV="$(git -C "${REPO_ROOT}" rev-parse --short HEAD)"
{
  printf "target\texit_status\twall_sec\tpeak_rss_kb\tswaps\tsource_sha256\trevision\n"
  grep '^STATS' "${TMP_LOG}" | awk -F'\t' -v rev="${REV}" '{printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n", $2, $3, $4, $5, $6, $7, rev}'
} > "${MODEL_DIR}/runs.tsv"

python3 -B - "${TMP_LOG}" "${MODEL_DIR}/axioms.tsv" <<'PY'
import re, sys
from pathlib import Path

log_text = Path(sys.argv[1]).read_text()
out_path = Path(sys.argv[2])
sections = re.split(r"^=== TARGET (\S+)[^\n]*\n", log_text, flags=re.M)
rows = []
for i in range(1, len(sections), 2):
    cur_target = sections[i]
    body = sections[i + 1]
    pat = re.compile(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        re.M | re.S,
    )
    for m in pat.finditer(body):
        decl = m.group(1)
        ax = "" if m.group(2) is None else " ".join(m.group(2).split())
        rows.append((cur_target, decl, ax))

with out_path.open("w") as fh:
    fh.write("target\tdeclaration\taxioms\n")
    for t, d, a in rows:
        fh.write(f"{t}\t{d}\t{a}\n")
print(f"Wrote {out_path} ({len(rows)} axiom records)")
PY

echo "=== 4. Wrote docs/v2-128/model/runs.tsv and docs/v2-128/model/axioms.tsv ==="
cat "${MODEL_DIR}/runs.tsv"
