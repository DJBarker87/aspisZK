#!/usr/bin/env bash
# Replay the Aspis V2-PIN-6 Lean 4.36.0-rc2 proof closure from an empty object
# directory and run the headline #print axioms audit against ALLOWLIST.tsv.
#
# Usage:
#   verify-v2.sh <work_dir> [-j N] [--pre-staged] [--skip-audit] [--check-only] [--stage-only]
#
# Required environment variables:
#   LEAN_BIN_DIR              directory containing pinned lean 4.36.0-rc2 (b35cb10c)
#   AENEAS_LEAN               pinned Aeneas backends/lean build (0d21a9ec, Mathlib 9d581dff)
#   ASPIS_V2_EMIT_DIR         raw V2-PIN-6 AspisV2 emission dir (Funs.lean 6449e344)
#   ASPIS_V2_PROVER_EMIT_DIR  raw V2-PIN-6 AspisV2Prover emission dir (Funs.lean 16506334)
#   ASPIS_V2_POOL_EMIT_DIR    raw V2-PIN-6 AspisV2Pool emission dir (Funs.lean 3083671b)
#
# Optional environment variables:
#   MEMORY_HIGH               systemd scope MemoryHigh (default: 6G)
#   MEMORY_MAX                systemd scope MemoryMax  (default: 8G)
#
# Every Lean compile and audit runs in its own capped scope:
#   systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0
set -euo pipefail
export LC_ALL=C

REPLAY_DIR=$(cd "$(dirname "$0")" && pwd)
V2_DIR=$(cd "$REPLAY_DIR/.." && pwd)

WORK=${1:?usage: verify-v2.sh <work_dir> [-j N] [--skip-audit] [--check-only] [--stage-only]}
shift

JOBS=1
PRE_STAGED=0
SKIP_AUDIT=0
CHECK_ONLY=0
STAGE_ONLY=0
while (($#)); do
  case "$1" in
    -j)
      JOBS=${2:? -j requires an integer}
      shift 2
      ;;
    --pre-staged)
      PRE_STAGED=1
      shift
      ;;
    --skip-audit)
      SKIP_AUDIT=1
      shift
      ;;
    --check-only)
      CHECK_ONLY=1
      shift
      ;;
    --stage-only)
      STAGE_ONLY=1
      shift
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

# 1. Verify committed V2-PIN-6 manifest offline first.
python3 -B "$REPLAY_DIR/build_manifest.py" --check
if ((CHECK_ONLY)); then
  exit 0
fi

# 2. Verify pinned Lean 4.36.0-rc2 toolchain and Aeneas/Mathlib library builds.
: "${LEAN_BIN_DIR:?set LEAN_BIN_DIR to pinned Lean 4.36.0-rc2 bin directory}"
: "${AENEAS_LEAN:?set AENEAS_LEAN to pinned Aeneas backends/lean directory}"
: "${ASPIS_V2_EMIT_DIR:?set ASPIS_V2_EMIT_DIR to raw V2-PIN-6 AspisV2 emission dir}"
: "${ASPIS_V2_PROVER_EMIT_DIR:?set ASPIS_V2_PROVER_EMIT_DIR to raw V2-PIN-6 AspisV2Prover emission dir}"
: "${ASPIS_V2_POOL_EMIT_DIR:?set ASPIS_V2_POOL_EMIT_DIR to raw V2-PIN-6 AspisV2Pool emission dir}"

LEAN_BIN="$LEAN_BIN_DIR/lean"
test -x "$LEAN_BIN" || { echo "Missing lean executable: $LEAN_BIN" >&2; exit 2; }

MEM_HIGH=${MEMORY_HIGH:-6G}
MEM_MAX=${MEMORY_MAX:-8G}
SCOPE=(systemd-run --user --scope -q -p "MemoryHigh=$MEM_HIGH" -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0)

LEAN_VER=$("${SCOPE[@]}" "$LEAN_BIN" --version)
grep -Fq "4.36.0-rc2" <<<"$LEAN_VER" || { echo "Wrong Lean version: $LEAN_VER" >&2; exit 2; }
grep -Fq "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a" <<<"$LEAN_VER" || { echo "Wrong Lean commit: $LEAN_VER" >&2; exit 2; }

AENEAS_REV=$(git -C "$AENEAS_LEAN" rev-parse HEAD)
[[ "$AENEAS_REV" == "0d21a9ec7bbbb110110cacc14464a47fd71c8705" ]] || {
  echo "Wrong Aeneas revision: $AENEAS_REV" >&2; exit 2
}
AENEAS_OLEAN_SHA=$(sha256sum "$AENEAS_LEAN/.lake/build/lib/lean/Aeneas.olean" | cut -d' ' -f1)
[[ "$AENEAS_OLEAN_SHA" == "1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608" ]] || {
  echo "Wrong Aeneas.olean SHA-256: $AENEAS_OLEAN_SHA" >&2; exit 2
}

# Check all pinned Mathlib / Lake package revisions recorded in SELECTION-V2.tsv.
python3 -B - "$REPLAY_DIR/SELECTION-V2.tsv" "$AENEAS_LEAN" <<'PY'
import csv, pathlib, subprocess, sys
sel, aeneas = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
for r in csv.DictReader(sel.open(), delimiter="\t"):
    if r["rule"] != "library" or not r["source_path"].startswith(".lake/packages/"):
        continue
    pkg = aeneas / r["source_path"]
    if not pkg.is_dir():
        raise SystemExit(f"Missing library package: {pkg}")
    rev = subprocess.check_output(["git", "-C", str(pkg), "rev-parse", "HEAD"], text=True).strip()
    if rev != r["sha256"]:
        raise SystemExit(f"Library pin mismatch for {r['module']}: {rev} != {r['sha256']}")
    if r["module"] != "Cli" and not (pkg / ".lake/build/lib/lean").is_dir():
        raise SystemExit(f"Missing prebuilt .olean directory for {r['module']}: {pkg}/.lake/build/lib/lean")
PY

# 3. Require a fresh empty object directory (never reuse another workspace's lib/).
if ((PRE_STAGED)); then
  test -d "$WORK/src" || { echo "Missing pre-staged $WORK/src" >&2; exit 2; }
  if [[ -e "$WORK/lib" ]] && find "$WORK/lib" -mindepth 1 -print -quit | grep -q .; then
    echo "Object directory must be empty: $WORK/lib" >&2
    exit 2
  fi
  WORK=$(cd "$WORK" && pwd)
else
  if [[ -e "$WORK" ]] && find "$WORK" -mindepth 1 -print -quit | grep -q .; then
    echo "Work directory must be empty: $WORK" >&2
    exit 2
  fi
  mkdir -p "$WORK"
  WORK=$(cd "$WORK" && pwd)

  # 4. Stage unified V2-PIN-6 source tree via port5b/stage.py --with-prover5 + overlays.
  python3 -B "$REPLAY_DIR/stage_pin5.py" \
    --verifier-raw "$ASPIS_V2_EMIT_DIR" \
    --prover-raw "$ASPIS_V2_PROVER_EMIT_DIR" \
    --pool-raw "$ASPIS_V2_POOL_EMIT_DIR" \
    "$WORK"
fi

# Verify staged tree matches SELECTION-V2.tsv byte-for-byte.
python3 -B "$REPLAY_DIR/build_manifest.py" --check --staged-src "$WORK/src"

mkdir -p "$WORK/lib" "$WORK/logs" "$WORK/audit"
if ((STAGE_ONLY)); then
  echo "Stage-only V2-PIN-6 check passed in $WORK/src"
  exit 0
fi

# Build unified LEAN_PATH reusing ONLY pinned Aeneas/Mathlib .olean directories.
LP="$WORK/lib:$AENEAS_LEAN/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
    LP="$LP:$pkg/.lake/build/lib/lean"
  fi
done

# 5. Compile every module in SELECTION-V2.tsv using a dependency-respecting DAG
#    pool of $JOBS workers; every Lean process runs in its own capped scope.
START_NS=$(date +%s%N)
set +e
python3 -B - \
  "$REPLAY_DIR" "$WORK" "$LEAN_BIN" "$LP" "$JOBS" "$MEM_HIGH" "$MEM_MAX" <<'PY'
import concurrent.futures as cf
import csv
import os
import pathlib
import re
import subprocess
import sys
import threading
import time
from collections import defaultdict

replay = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])
lean_bin = sys.argv[3]
lean_path = sys.argv[4]
jobs = int(sys.argv[5])
mem_high = sys.argv[6]
mem_max = sys.argv[7]

sys.path.insert(0, str(replay))
import build_manifest as bm

sel_rows = [
    r for r in csv.DictReader((replay / "SELECTION-V2.tsv").open(), delimiter="\t")
    if r["rule"] not in ("toolchain", "library", "fixture")
]
by_mod = {r["module"]: r for r in sel_rows}
all_mods = set(by_mod.keys())

# Compute exact in-closure dependency edges from staged sources.
indeg: dict[str, int] = {}
rev: dict[str, list[str]] = defaultdict(list)
for r in sel_rows:
    m = r["module"]
    p = work / "src" / (m.replace(".", "/") + ".lean")
    ds = sorted({d for d in bm.parse_imports(p.read_text()) if d in all_mods})
    indeg[m] = len(ds)
    for d in ds:
        rev[d].append(m)

total = len(sel_rows)
ready = [r["module"] for r in sel_rows if indeg[r["module"]] == 0]
runs_path = work / "runs.tsv"
runs_fh = runs_path.open("w", newline="")
runs_fh.write("order\tmodule\texit\twall_s\tpeak_rss_KiB\tswaps\tsource_sha256\n")
runs_fh.flush()

lock = threading.Lock()
done = 0
failed = 0
failed_mods: list[str] = []
max_rss = 0
total_swaps = 0
last_progress = time.monotonic()

def compile_one(mod: str):
    r = by_mod[mod]
    rel = mod.replace(".", "/")
    olean = work / "lib" / f"{rel}.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    src = work / "src" / f"{rel}.lean"
    log_file = work / "logs" / f"{mod}.log"
    time_file = work / "logs" / f"{mod}.time"
    extra = r["flags"].split() if r["flags"] else []
    cmd = [
        "systemd-run", "--user", "--scope", "-q",
        "-p", f"MemoryHigh={mem_high}",
        "-p", f"MemoryMax={mem_max}",
        "-p", "MemorySwapMax=0",
        "/usr/bin/time", "-q", "-o", str(time_file), "-f", "%x\t%e\t%M\t%W",
        "env", f"LEAN_PATH={lean_path}", lean_bin,
        "-j1", "-M7000", "-DElab.async=false",
        *extra, "-R", str(work / "src"),
        "-o", str(olean), str(src),
    ]
    with log_file.open("w") as lf:
        res = subprocess.run(cmd, stdout=lf, stderr=subprocess.STDOUT)
    ec, wall, rss, swaps = res.returncode, "0", 0, 0
    if time_file.is_file():
        parts = time_file.read_text().strip().splitlines()[-1].split("\t")
        if len(parts) == 4:
            ec, wall, rss, swaps = int(parts[0]), parts[1], int(parts[2]), int(parts[3])
    bad_log = False
    if res.returncode == 0 and log_file.is_file():
        txt = log_file.read_text(errors="replace")
        if re.search(r"sorryAx|uses 'sorry'|: error:", txt):
            bad_log = True
    return r["order"], mod, res.returncode, wall, rss, swaps, r["sha256"], bad_log

pending = set(all_mods)
inflight: dict[cf.Future, str] = {}
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
    while (ready or inflight) and failed == 0:
        while ready and len(inflight) < jobs:
            m = ready.pop(0)
            fut = pool.submit(compile_one, m)
            inflight[fut] = m
        if not inflight:
            break
        done_futs, _ = cf.wait(inflight.keys(), return_when=cf.FIRST_COMPLETED)
        for fut in done_futs:
            m = inflight.pop(fut)
            ord_s, mod, rc, wall, rss, swaps, sha, bad_log = fut.result()
            pending.discard(mod)
            if rss > max_rss:
                max_rss = rss
            total_swaps += swaps
            runs_fh.write(f"{ord_s}\t{mod}\t{rc}\t{wall}\t{rss}\t{swaps}\t{sha}\n")
            runs_fh.flush()
            if rc != 0 or swaps != 0 or bad_log:
                failed += 1
                failed_mods.append(mod)
                reason = "sorry/error" if bad_log else (f"swaps={swaps}" if swaps else f"exit={rc}")
                print(f"FAIL {mod} ({reason}) wall={wall}s rss={rss}KiB", file=sys.stderr, flush=True)
                lf = work / "logs" / f"{mod}.log"
                if lf.is_file():
                    tail = "\n".join(lf.read_text(errors="replace").splitlines()[-40:])
                    print(tail, file=sys.stderr, flush=True)
                continue
            done += 1
            if done % 50 == 0 or done == total or wall and float(wall) >= 30.0:
                print(f"[{done}/{total}] {mod} exit=0 wall={wall}s rss={rss}KiB swaps=0", flush=True)
            for nxt in rev[mod]:
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    ready.append(nxt)
runs_fh.close()
blocked = len(pending)
(work / "compile_counts.txt").write_text(f"{total} {done} {failed} {blocked} {max_rss} {total_swaps}\n")
if failed:
    raise SystemExit(1)
print(f"Compiled {done}/{total} modules (max_rss_KiB={max_rss}, swaps={total_swaps})", flush=True)
PY
COMPILE_RC=$?
set -e

read -r TOTAL DONE FAILED BLOCKED MAX_RSS TOTAL_SWAPS < "$WORK/compile_counts.txt"

# 6. Run #print axioms audit over all built headlines against ALLOWLIST.tsv.
AXIOMS_TSV="$WORK/axioms.tsv"
printf 'group\tmodule\tdeclaration\taudit_bucket\taxiom_profile\tstatus\taxioms\n' > "$AXIOMS_TSV"
AXIOMS_OK=yes
HEADLINES_TOTAL=0
HEADLINES_OK=0

if ((COMPILE_RC == 0 && SKIP_AUDIT == 0)); then
  audit_rc=0
  python3 -B - \
    "$REPLAY_DIR" "$WORK" "$LEAN_BIN" "$LP" "$MEM_HIGH" "$MEM_MAX" "$JOBS" <<'PY' || audit_rc=$?
import concurrent.futures as cf
import csv, os, pathlib, re, subprocess, sys
from collections import defaultdict

replay = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])
lean_bin = sys.argv[3]
lean_path = sys.argv[4]
mem_high = sys.argv[5]
mem_max = sys.argv[6]
jobs = int(sys.argv[7])

headlines = list(csv.DictReader((replay / "HEADLINES.tsv").open(), delimiter="\t"))

raw_allow: dict[str, set[str]] = defaultdict(set)
for r in csv.DictReader((replay / "ALLOWLIST.tsv").open(), delimiter="\t"):
    raw_allow[r["profile"]].add(r["axiom"])

allow_map = {
    "standard": set(raw_allow["standard"]),
    "verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"],
    "verifier_host": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"],
    "verifier_adapter_host": (
        raw_allow["standard"] | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"] | raw_allow["verifier_adapter_host"]
    ),
    "prover_host": raw_allow["standard"] | raw_allow["prover_host"],
    "pool_host": raw_allow["standard"] | raw_allow["pool_host"],
    "joint_prover_verifier": (
        raw_allow["standard"] | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"] | raw_allow["prover_host"]
    ),
    "joint_pool_verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["pool_host"],
    "joint_pool_verifier_host": (
        raw_allow["standard"] | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"] | raw_allow["pool_host"]
    ),
    "joint_pool_verifier_adapter": (
        raw_allow["standard"] | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"] | raw_allow["verifier_adapter_host"] | raw_allow["pool_host"]
    ),
    "joint_all": (
        raw_allow["standard"] | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"] | raw_allow["verifier_adapter_host"]
        | raw_allow["prover_host"] | raw_allow["pool_host"]
    ),
}
forbidden = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

by_mod: dict[str, list[dict[str, str]]] = defaultdict(list)
for r in headlines:
    by_mod[r["module"]].append(r)

audit_dir = work / "audit"
env = dict(os.environ, LEAN_PATH=lean_path, LC_ALL="C")

def audit_one(mod: str):
    items = by_mod[mod]
    lines = [f"import {mod}", ""]
    for r in items:
        lines.append(f"#print axioms {r['declaration']}")
    audit_file = audit_dir / f"{mod}.lean"
    audit_file.write_text("\n".join(lines) + "\n")
    out_file = audit_dir / f"{mod}.out"
    time_file = audit_dir / f"{mod}.time"
    cmd = [
        "systemd-run", "--user", "--scope", "-q",
        "-p", f"MemoryHigh={mem_high}",
        "-p", f"MemoryMax={mem_max}",
        "-p", "MemorySwapMax=0",
        "/usr/bin/time", "-q", "-o", str(time_file), "-f", "%x\t%e\t%M\t%W",
        lean_bin, "-j1", "-M7000", "-DElab.async=false", str(audit_file),
    ]
    with out_file.open("w") as fh:
        res = subprocess.run(cmd, stdout=fh, stderr=subprocess.STDOUT, env=env)
    return mod, res.returncode, out_file.read_text(errors="replace")

all_rows = []
failures = []
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
    results = dict((m, (rc, txt)) for m, rc, txt in pool.map(audit_one, sorted(by_mod)))

for mod in sorted(by_mod):
    items = by_mod[mod]
    rc, text = results[mod]
    if rc != 0:
        print(f"Audit module {mod} exited {rc}:\n{text[-2000:]}", file=sys.stderr)
        failures.append(f"MOD_EXIT_{mod}={rc}")
    reported: dict[str, set[str]] = {}
    for name, ax_str in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
        reported[name] = {a.strip() for a in re.sub(r"\s+", " ", ax_str).split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        reported[name] = set()

    for r in items:
        decl = r["declaration"]
        prof = r["axiom_profile"]
        if decl not in reported:
            failures.append(f"MISSING axiom report for {decl}")
            all_rows.append((r, "MISSING", ""))
            continue
        deps = reported[decl]
        bad_forb = deps & forbidden
        bad_extra = deps - allow_map[prof]
        if bad_forb or bad_extra:
            status = "FAIL"
            failures.append(f"DISALLOWED axioms for {decl} ({prof}): {sorted(bad_forb | bad_extra)}")
        else:
            status = "PASS"
        all_rows.append((r, status, ",".join(sorted(deps))))

with (work / "axioms.tsv").open("a", newline="") as fh:
    w = csv.writer(fh, delimiter="\t", lineterminator="\n")
    for r, status, ax in all_rows:
        w.writerow([r["group"], r["module"], r["declaration"], r["audit_bucket"], r["axiom_profile"], status, ax])

passed = sum(1 for _, st, _ in all_rows if st == "PASS")
(work / "audit/counts.txt").write_text(f"{passed} {len(all_rows)}\n")
if failures:
    for msg in failures[:40]:
        print(msg, file=sys.stderr)
    raise SystemExit(1)
print(f"Axiom audit passed: {passed}/{len(all_rows)} headlines across {len(buckets)} bucket(s)")
PY
  if ((audit_rc != 0)); then
    AXIOMS_OK=no
  fi
  if [[ -f "$WORK/audit/counts.txt" ]]; then
    read -r HEADLINES_OK HEADLINES_TOTAL < "$WORK/audit/counts.txt"
  fi
else
  AXIOMS_OK=skipped
fi

END_NS=$(date +%s%N)
ELAPSED_S=$(awk -v s="$START_NS" -v e="$END_NS" 'BEGIN { printf "%.1f", (e - s) / 1000000000.0 }')
STATUS="done"
if ((COMPILE_RC != 0)) || [[ "$AXIOMS_OK" == "no" ]]; then
  STATUS="failed"
fi

SUMMARY_LINE="total: $TOTAL | done: $DONE | failed: $FAILED | blocked: $BLOCKED | headlines: $HEADLINES_OK/$HEADLINES_TOTAL | axioms_ok: $AXIOMS_OK | elapsed_s: $ELAPSED_S | max_rss_KiB: $MAX_RSS | swaps: $TOTAL_SWAPS | jobs: $JOBS"

cat > "$WORK/SUMMARY.txt" <<EOF
updated_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)
status: $STATUS
elapsed_s: $ELAPSED_S
max_rss_KiB: $MAX_RSS
swaps: $TOTAL_SWAPS
axioms_ok: $AXIOMS_OK
jobs: $JOBS
$SUMMARY_LINE
EOF

echo "$SUMMARY_LINE"
[[ "$STATUS" == "done" ]]
