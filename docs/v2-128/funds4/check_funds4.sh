#!/usr/bin/env bash
# Clean-room single-file capped replay of all docs/v2-128/funds4/* modules on BUILD_HOST.
# Usage:
#   BUILD_USER=<user> BUILD_HOST=<host> BUILD_ROOT=<remote_base> WORK_DIR=<remote_work> \
#     AENEAS_LEAN=<remote_aeneas_lean> LEAN_BIN=<remote_lean_bin> \
#     bash docs/v2-128/funds4/check_funds4.sh
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
FUNDS4_DIR="${REPO_ROOT}/docs/v2-128/funds4"

: "${BUILD_USER:?Set BUILD_USER}"
: "${BUILD_HOST:?Set BUILD_HOST}"
: "${BUILD_ROOT:?Set BUILD_ROOT (remote directory containing pinned V2 lib trees)}"
: "${WORK_DIR:?Set WORK_DIR (remote scratch workspace for funds4)}"
: "${AENEAS_LEAN:?Set AENEAS_LEAN (remote Aeneas lean backend directory)}"
: "${LEAN_BIN:?Set LEAN_BIN (remote Lean 4.36.0-rc2 binary)}"

MEM_HIGH="${MEM_HIGH:-6G}"
MEM_MAX="${MEM_MAX:-8G}"
LEAN_MEM_MB="${LEAN_MEM_MB:-7000}"
SSH_OPTS=(-o ServerAliveInterval=30 -o ServerAliveCountMax=30)

MODULES=(
  AdaptiveCpiBridge24
  Cost3Soundness24
  NativePoolHandlers24
  TheoremA5V2Pin2V4
  NonVacuityV4
)

echo "=== 1. Verifying V2-PIN-2 and V2-PIN-1 pins locally ==="
env -u AENEAS_LEAN bash "${REPO_ROOT}/docs/v2-128/pin_check2.sh" "${REPO_ROOT}"
env -u AENEAS_LEAN bash "${REPO_ROOT}/docs/v2-128/pin_check.sh" "${REPO_ROOT}"

echo "=== 2. Uploading docs/v2-128/funds4/*.lean and joint_externals.py to BUILD_USER@BUILD_HOST ==="
ssh "${SSH_OPTS[@]}" "${BUILD_USER}@${BUILD_HOST}" "mkdir -p '${WORK_DIR}/src/funds4' '${WORK_DIR}/lib/funds4'"
scp "${SSH_OPTS[@]}" "${FUNDS4_DIR}"/*.lean "${FUNDS4_DIR}/joint_externals.py" \
  "${BUILD_USER}@${BUILD_HOST}:${WORK_DIR}/src/funds4/"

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

# Verify unified AspisV2Pool/FunsExternal.lean digest matches funds4/joint_externals.py
EXT_SHA="$(sha256sum "${W}/src/AspisV2Pool/FunsExternal.lean" | awk '{print $1}')"
if [ "${EXT_SHA}" != "80604dc38c2c2437dcb51831964ea3394e5f3b820218e3c0b7c02013b9c69722" ]; then
  echo "ERROR: AspisV2Pool/FunsExternal.lean sha256=${EXT_SHA}, expected 80604dc38c2c2437dcb51831964ea3394e5f3b820218e3c0b7c02013b9c69722" >&2
  exit 2
fi

rm -rf "${W}/lib/funds4"
mkdir -p "${W}/lib/funds4"

LP="${W}/lib:${B}/campaign.VhmaCyy1:${B}/fwd8-resume.4kWS0ay6/lib:${B}/iff-20261220/lib:${B}/bchlink.zCi22z5M/lib:${B}/cost3fix-20261220/lib:${B}/zk436-20261220/lib:${B}/xcost2ref-20261220/lib:${B}/v2-funds-20261219/funds-lean/lib:${B}/port436-work/lib:${B}/xcost-20261219/lib:${B}/xcost2-20261220/lib:${AENEAS_LEAN}/.lake/build/lib/lean"
for pkg in "${AENEAS_LEAN}"/.lake/packages/*; do
  LP="${LP}:${pkg}/.lake/build/lib/lean"
done

for MOD in "${MODULES[@]}"; do
  SRC_SHA="$(sha256sum "${W}/src/funds4/${MOD}.lean" | awk '{print $1}')"
  echo "=== TARGET funds4.${MOD} sha256=${SRC_SHA} ==="
  systemd-run --user --scope \
    -p "MemoryHigh=${MEM_HIGH}" -p "MemoryMax=${MEM_MAX}" -p MemorySwapMax=0 \
    env LEAN_PATH="${LP}" /usr/bin/time -f "STATS\tfunds4.${MOD}\t%x\t%e\t%M\t%W\t${SRC_SHA}" \
    "${LEAN_BIN}" -j1 "-M${LEAN_MEM_MB}" -DElab.async=false \
    -R "${W}/src" -o "${W}/lib/funds4/${MOD}.olean" "${W}/src/funds4/${MOD}.lean" 2>&1
done
REMOTE

if grep -qE "sorryAx|warning:|error:" "${TMP_LOG}"; then
  echo "ERROR: clean-room replay emitted sorryAx, warning, or error" >&2
  grep -nE "sorryAx|warning:|error:" "${TMP_LOG}" >&2
  exit 1
fi

REV="$(git -C "${REPO_ROOT}" rev-parse --short HEAD)"
{
  printf "target\texit_status\twall_sec\tpeak_rss_kb\tswaps\tsource_sha256\trevision\n"
  grep '^STATS' "${TMP_LOG}" | awk -F'\t' -v rev="${REV}" '{printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n", $2, $3, $4, $5, $6, $7, rev}'
} > "${FUNDS4_DIR}/runs.tsv"

grep -E "^=== TARGET |depends on axioms:|^\s+[A-Za-z0-9_.']+,?\]?$" "${TMP_LOG}" \
  > "${FUNDS4_DIR}/axioms.txt" || true

echo "=== 4. Wrote docs/v2-128/funds4/runs.tsv and docs/v2-128/funds4/axioms.txt ==="
cat "${FUNDS4_DIR}/runs.tsv"
