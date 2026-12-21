#!/usr/bin/env bash
# Replay the Aspis V2-PIN-2 Lean 4.36.0-rc2 proof closure from an empty object
# directory and run the headline #print axioms audit against ALLOWLIST.tsv.
#
# Usage:
#   verify-v2.sh <work_dir> [--prefix N] [--headline <module>] [--skip-audit] [--check-only] [--stage-only]
#
# Required environment variables:
#   LEAN_BIN_DIR              directory containing pinned lean 4.36.0-rc2 (b35cb10c)
#   AENEAS_LEAN               pinned Aeneas backends/lean build (0d21a9ec, Mathlib 9d581dff)
#
# Required when the selected target set includes the corresponding emitted crate:
#   ASPIS_V2_EMIT_DIR         directory containing AspisV2/{Types,Funs}{,External,_Template}.lean
#   ASPIS_V2_PROVER_EMIT_DIR  directory containing AspisV2Prover/{Types,Funs}{,External,_Template}.lean
#   ASPIS_V2_POOL_EMIT_DIR    directory containing AspisV2Pool/{Types,Funs}{,External,_Template}.lean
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
REPO_ROOT=$(cd "$V2_DIR/../.." && pwd)

WORK=${1:?usage: verify-v2.sh <work_dir> [--prefix N] [--headline <module>] [--skip-audit] [--check-only]}
shift

PREFIX_N=""
HEADLINE_MOD=""
SKIP_AUDIT=0
CHECK_ONLY=0
STAGE_ONLY=0
while (($#)); do
  case "$1" in
    --prefix)
      PREFIX_N=${2:?--prefix requires an integer}
      shift 2
      ;;
    --headline)
      HEADLINE_MOD=${2:?--headline requires a module name}
      shift 2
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

if [[ -n "$PREFIX_N" && -n "$HEADLINE_MOD" ]]; then
  echo "Specify at most one of --prefix and --headline" >&2
  exit 2
fi

# 1. Verify committed manifest integrity against repository sources.
python3 -B "$REPLAY_DIR/build_manifest.py" --check
if ((CHECK_ONLY)); then
  exit 0
fi

# 2. Verify pinned Lean 4.36.0-rc2 toolchain and Aeneas/Mathlib library builds.
: "${LEAN_BIN_DIR:?set LEAN_BIN_DIR to pinned Lean 4.36.0-rc2 bin directory}"
: "${AENEAS_LEAN:?set AENEAS_LEAN to pinned Aeneas backends/lean directory}"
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
  echo "Wrong Aeneas revision: $AENEAS_REV" >&2; exit 2;
}
AENEAS_OLEAN_SHA=$(sha256sum "$AENEAS_LEAN/.lake/build/lib/lean/Aeneas.olean" | cut -d' ' -f1)
[[ "$AENEAS_OLEAN_SHA" == "1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608" ]] || {
  echo "Wrong Aeneas.olean SHA-256: $AENEAS_OLEAN_SHA" >&2; exit 2;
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

# 3. Require an empty object directory in <work_dir>.
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)
mkdir -p "$WORK/src" "$WORK/lib" "$WORK/logs" "$WORK/audit"
if find "$WORK/lib" -mindepth 1 -print -quit | grep -q .; then
  echo "Object directory must be empty: $WORK/lib" >&2
  exit 2
fi

# Build the single unified LEAN_PATH reusing only pinned Aeneas/Mathlib builds.
LP="$WORK/lib:$AENEAS_LEAN/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
    LP="$LP:$pkg/.lake/build/lib/lean"
  fi
done

# 4. Select targets (full closure, --prefix N, or --headline <module>) and stage
#    all required .lean sources and elaboration-time binary fixtures into $WORK/src.
python3 -B - \
  "$REPO_ROOT" "$REPLAY_DIR" "$WORK" \
  "$PREFIX_N" "$HEADLINE_MOD" \
  "${ASPIS_V2_EMIT_DIR:-}" "${ASPIS_V2_PROVER_EMIT_DIR:-}" "${ASPIS_V2_POOL_EMIT_DIR:-}" <<'PY'
import csv, hashlib, pathlib, re, shutil, subprocess, sys, tempfile

repo = pathlib.Path(sys.argv[1])
replay = pathlib.Path(sys.argv[2])
work = pathlib.Path(sys.argv[3])
prefix_n = sys.argv[4]
headline_mod = sys.argv[5]
emit_dirs = {
    "AspisV2": pathlib.Path(sys.argv[6]) if sys.argv[6] else None,
    "AspisV2Prover": pathlib.Path(sys.argv[7]) if sys.argv[7] else None,
    "AspisV2Pool": pathlib.Path(sys.argv[8]) if sys.argv[8] else None,
}

v2 = replay.parent
src_root = work / "src"

def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

sel_rows = []
fixtures = []
with (replay / "SELECTION-V2.tsv").open() as fh:
    for r in csv.DictReader(fh, delimiter="\t"):
        if r["rule"] in ("toolchain", "library"):
            continue
        if r["rule"] == "fixture":
            fixtures.append(r)
            continue
        sel_rows.append(r)

by_mod = {r["module"]: r for r in sel_rows}

if prefix_n:
    n = int(prefix_n)
    if n < 1 or n > len(sel_rows):
        raise SystemExit(f"--prefix {n} out of range 1..{len(sel_rows)}")
    plan = sel_rows[:n]
elif headline_mod:
    if headline_mod not in by_mod:
        raise SystemExit(f"--headline module not in SELECTION-V2.tsv: {headline_mod}")
    # Recompute exact dependencies via build_manifest helpers to slice cleanly.
    sys.path.insert(0, str(replay))
    import build_manifest as bm
    mod_index, _ = bm.build_release_root_index()
    gen_src = bm.generate_dynamic_sources()
    obs_specs = bm.load_observe_specs()
    _, deps_map, _ = bm.compute_closure([headline_mod], mod_index, gen_src, obs_specs)
    want = set(deps_map.keys())
    plan = [r for r in sel_rows if r["module"] in want]
else:
    plan = sel_rows

plan_mods = {r["module"] for r in plan}

# Stage needed emitted Aeneas crates first (and verify pinned hashes).
def find_emit_file(base: pathlib.Path, crate: str, stem: str) -> pathlib.Path:
    candidates = [
        base / crate / f"{stem}.lean",
        base / f"{stem}.lean",
        base / "src" / crate / f"{stem}.lean",
        base / "raw" / crate / f"{stem}.lean",
    ]
    if stem.endswith("External"):
        candidates.extend([
            base / crate / f"{stem}_Template.lean",
            base / f"{stem}_Template.lean",
            base / "raw" / crate / f"{stem}_Template.lean",
        ])
    for c in candidates:
        if c.is_file():
            return c
    raise SystemExit(f"Could not locate {crate}/{stem}.lean under {base}")

for crate in ("AspisV2", "AspisV2Prover", "AspisV2Pool"):
    needed = [r for r in plan if r["module"].startswith(crate + ".")]
    if not needed:
        continue
    ed = emit_dirs[crate]
    if ed is None or not ed.is_dir():
        env_var = {"AspisV2": "ASPIS_V2_EMIT_DIR", "AspisV2Prover": "ASPIS_V2_PROVER_EMIT_DIR", "AspisV2Pool": "ASPIS_V2_POOL_EMIT_DIR"}[crate]
        raise SystemExit(f"Selected targets require {crate}; set {env_var}")
    dest_dir = src_root / crate
    dest_dir.mkdir(parents=True, exist_ok=True)
    if crate == "AspisV2Pool":
        raw_pool_dir = find_emit_file(ed, crate, "Types").parent
        subprocess.run(
            [sys.executable, "-B", str(v2 / "funds4/joint_externals.py"), str(raw_pool_dir), str(dest_dir)],
            check=True,
        )
        for r in needed:
            stem = r["module"].split(".", 1)[1]
            dest = dest_dir / f"{stem}.lean"
            if sha256_file(dest) != r["sha256"]:
                raise SystemExit(f"SHA-256 mismatch for {r['module']}: {sha256_file(dest)} != {r['sha256']}")
        continue
    if crate == "AspisV2Prover":
        raw_prover_dir = find_emit_file(ed, crate, "Types").parent
        subprocess.run(
            [sys.executable, "-B", str(v2 / "model/joint_prover_externals.py"), str(raw_prover_dir), str(dest_dir)],
            check=True,
        )
        for r in needed:
            stem = r["module"].split(".", 1)[1]
            dest = dest_dir / f"{stem}.lean"
            if sha256_file(dest) != r["sha256"]:
                raise SystemExit(f"SHA-256 mismatch for {r['module']}: {sha256_file(dest)} != {r['sha256']}")
        continue
    for r in needed:
        stem = r["module"].split(".", 1)[1]
        dest = dest_dir / f"{stem}.lean"
        fsrc = find_emit_file(ed, crate, stem)
        shutil.copyfile(fsrc, dest)
        if crate == "AspisV2" and stem == "FunsExternal":
            h = sha256_file(dest)
            if h == "55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181":
                subprocess.run([sys.executable, "-B", str(v2 / "refine/library.py"), str(src_root)], check=True)
                subprocess.run([sys.executable, "-B", str(v2 / "refine/library4.py"), str(src_root)], check=True)
            elif h == "ba86a34a4948ed7fda35c96a69ba1240c9ac4a52692f5894ad236b4a70b7e29e":
                subprocess.run([sys.executable, "-B", str(v2 / "refine/library4.py"), str(src_root)], check=True)
        if sha256_file(dest) != r["sha256"]:
            raise SystemExit(f"SHA-256 mismatch for {r['module']}: {sha256_file(dest)} != {r['sha256']}")

# Stage generated sources if needed.
if {"Transfer", "Transfer3"}.intersection(plan_mods):
    subprocess.run([sys.executable, "-B", str(v2 / "campaign/transfer.py"), "--pin3"], cwd=src_root, check=True)

if "Cells" in plan_mods:
    powers_text = (v2 / "lean436/Sound/Powers.lean").read_text()
    start = powers_text.index("  have h0 := start x")
    cells = powers_text[start : powers_text.index("  exact separate", start)].strip() + "\n"
    def cell(i: int) -> str:
        row = next(r for r in cells.splitlines() if f"have h{i} :=" in r)
        return row[row.index("⟨") : row.index("⟩") + 1]
    (src_root / "Cells.lean").write_text(
        f"import Sound.Powers\n"
        f"namespace V2.Refine\n"
        f"open V2.Sound V2.Sound.Certificate\n\n"
        f"theorem rootPowers {{K : Type}} [Field K] [CharP K p] (x : K) (hx : x^5 = x+6) :\n"
        f"    x^(2^31 : ℕ) = val x {cell(31)} ∧\n"
        f"    x^(2^32 : ℕ) = val x {cell(32)} ∧\n"
        f"    x^(2^62 : ℕ) = val x {cell(62)} := by\n"
        f"  {cells}\n"
        f"  exact ⟨h31,h32,h62⟩\n\n"
        f"#print axioms rootPowers\n"
        f"end V2.Refine\n"
    )

if any(r["source_path"].startswith("gen:docs/v2-128/refine/online_sources.py:") for r in plan):
    subprocess.run([sys.executable, "-B", str(v2 / "refine/online_sources.py"), str(src_root)], check=True)

if any(r["rule"] == "generated-refine-emit" for r in plan):
    subprocess.run([sys.executable, "-B", str(v2 / "refine/histories.py"), str(src_root)], check=True)

if "Reference" in plan_mods:
    (src_root / "Reference.lean").write_bytes(
        subprocess.check_output([sys.executable, "-B", str(v2 / "redirect/reference.py")])
    )

if "Coupling" in plan_mods:
    (src_root / "Coupling.lean").write_bytes(
        subprocess.check_output([sys.executable, "-B", str(v2 / "redirect/coupling.py")])
    )

if "Witness" in plan_mods:
    (src_root / "Witness.lean").write_bytes(
        subprocess.check_output([sys.executable, "-B", str(v2 / "redirect2/witness.py")])
    )

if any(m.startswith("Priv3.") for m in plan_mods):
    subprocess.run([sys.executable, "-B", str(v2 / "priv3/generate.py"), str(src_root)], check=True)

# Stage all repository .lean files in plan and verify every SHA-256.
for r in plan:
    rel = pathlib.Path(r["module"].replace(".", "/") + ".lean")
    dest = src_root / rel
    if not r["source_path"].startswith(("emit:", "gen:")):
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / r["source_path"], dest)
    if not dest.is_file():
        raise SystemExit(f"Missing staged file: {dest}")
    got = sha256_file(dest)
    if got != r["sha256"]:
        raise SystemExit(f"SHA-256 mismatch for {r['module']}: {got} != {r['sha256']}")

# Stage elaboration-time binary fixtures whenever needed.
for fx in fixtures:
    stage_rel = fx["module"].split("fixture:", 1)[1]
    dest = src_root / stage_rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(repo / fx["source_path"], dest)
    if sha256_file(dest) != fx["sha256"]:
        raise SystemExit(f"Fixture SHA-256 mismatch: {stage_rel}")

# Emit staged plan TSV for the bash build loop.
with (work / "plan.tsv").open("w", newline="") as fh:
    w = csv.writer(fh, delimiter="\t", lineterminator="\n")
    w.writerow(["order", "module", "rule", "sha256", "flags"])
    for r in plan:
        w.writerow([r["order"], r["module"], r["rule"], r["sha256"], r["flags"]])

print(f"Staged {len(plan)} modules into {src_root} (all SHA-256 digests verified)")
PY

if ((STAGE_ONLY)); then
  echo "Stage-only check passed: $(($(wc -l < "$WORK/plan.tsv") - 1)) modules staged and verified in $WORK/src"
  exit 0
fi

# 5. Compile every module in dependency order inside its own capped systemd scope.
START_NS=$(date +%s%N)
RUNS_TSV="$WORK/runs.tsv"
printf 'order\tmodule\texit\twall_s\tpeak_rss_KiB\tswaps\tsource_sha256\n' > "$RUNS_TSV"

TOTAL=$(($(wc -l < "$WORK/plan.tsv") - 1))
DONE=0
FAILED=0
MAX_RSS=0
TOTAL_SWAPS=0

while IFS=$'\t' read -r ord mod rule sha flags; do
  [[ "$ord" == "order" ]] && continue
  rel="${mod//./\/}"
  mkdir -p "$WORK/lib/$(dirname "$rel")"
  time_file="$WORK/logs/$mod.time"
  log_file="$WORK/logs/$mod.log"
  extra_flags=()
  if [[ -n "$flags" ]]; then
    read -r -a extra_flags <<<"$flags"
  fi
  rc=0
  "${SCOPE[@]}" /usr/bin/time -q -o "$time_file" -f '%x\t%e\t%M\t%W' \
    env LEAN_PATH="$LP" "$LEAN_BIN" -j1 -M7000 -DElab.async=false \
    "${extra_flags[@]}" -R "$WORK/src" \
    -o "$WORK/lib/$rel.olean" "$WORK/src/$rel.lean" \
    >"$log_file" 2>&1 || rc=$?
  IFS=$'\t' read -r ec wall rss swaps < <(tail -n 1 "$time_file")
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$ord" "$mod" "$rc" "$wall" "$rss" "$swaps" "$sha" >> "$RUNS_TSV"
  printf '[%d/%d] %s exit=%s wall=%ss rss=%sKiB swaps=%s\n' "$((DONE + 1))" "$TOTAL" "$mod" "$rc" "$wall" "$rss" "$swaps"
  (( rss > MAX_RSS )) && MAX_RSS=$rss
  TOTAL_SWAPS=$((TOTAL_SWAPS + swaps))
  if ((rc != 0)); then
    FAILED=$((FAILED + 1))
    echo "FAIL $mod (exit=$rc)" >&2
    tail -n 60 "$log_file" >&2
    break
  fi
  if ((swaps != 0)); then
    FAILED=$((FAILED + 1))
    echo "FAIL $mod (nonzero swaps=$swaps)" >&2
    break
  fi
  if grep -Eq "sorryAx|uses 'sorry'|: error:" "$log_file"; then
    FAILED=$((FAILED + 1))
    echo "FAIL $mod (sorry or error in log)" >&2
    tail -n 60 "$log_file" >&2
    break
  fi
  DONE=$((DONE + 1))
done < "$WORK/plan.tsv"

# 6. Run the #print axioms audit over all built headlines against ALLOWLIST.tsv.
AXIOMS_TSV="$WORK/axioms.tsv"
printf 'group\tmodule\tdeclaration\taudit_bucket\taxiom_profile\tstatus\taxioms\n' > "$AXIOMS_TSV"
AXIOMS_OK=yes
HEADLINES_TOTAL=0
HEADLINES_OK=0

if ((FAILED == 0 && SKIP_AUDIT == 0)); then
  audit_rc=0
  python3 -B - \
    "$REPLAY_DIR" "$WORK" "$LEAN_BIN" "$LP" "$MEM_HIGH" "$MEM_MAX" <<'PY' || audit_rc=$?
import csv, os, pathlib, re, subprocess, sys
from collections import defaultdict

replay = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])
lean_bin = sys.argv[3]
lean_path = sys.argv[4]
mem_high = sys.argv[5]
mem_max = sys.argv[6]

built = {r["module"] for r in csv.DictReader((work / "plan.tsv").open(), delimiter="\t")}
headlines = [
    r for r in csv.DictReader((replay / "HEADLINES.tsv").open(), delimiter="\t")
    if r["module"] in built
]

# Build cumulative allow-lists per axiom_profile.
raw_allow: dict[str, set[str]] = defaultdict(set)
for r in csv.DictReader((replay / "ALLOWLIST.tsv").open(), delimiter="\t"):
    raw_allow[r["profile"]].add(r["axiom"])

allow_map = {
    "standard": set(raw_allow["standard"]),
    "verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"],
    "verifier_host": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"],
    "verifier_adapter_host": (
        raw_allow["standard"]
        | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"]
        | raw_allow["verifier_adapter_host"]
    ),
    "prover_host": raw_allow["standard"] | raw_allow["prover_host"],
    "pool_host": raw_allow["standard"] | raw_allow["pool_host"],
    "joint_pool_verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["pool_host"],
    "joint_pool_verifier_host": (
        raw_allow["standard"]
        | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"]
        | raw_allow["pool_host"]
    ),
    "joint_pool_verifier_adapter": (
        raw_allow["standard"]
        | raw_allow["verifier_pure"]
        | raw_allow["verifier_host"]
        | raw_allow["verifier_adapter_host"]
        | raw_allow["pool_host"]
    ),
}
forbidden = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

buckets: dict[str, list[dict[str, str]]] = defaultdict(list)
for r in headlines:
    buckets[r["audit_bucket"]].append(r)

audit_dir = work / "audit"
env = dict(os.environ, LEAN_PATH=lean_path, LC_ALL="C")

all_rows = []
failures = []
for bucket in sorted(buckets):
    items = buckets[bucket]
    mods = list(dict.fromkeys(r["module"] for r in items))
    lines = [f"import {m}" for m in mods]
    lines.append("")
    for r in items:
        lines.append(f"#print axioms {r['declaration']}")
    audit_file = audit_dir / f"audit_{bucket}.lean"
    audit_file.write_text("\n".join(lines) + "\n")
    out_file = audit_dir / f"audit_{bucket}.out"
    time_file = audit_dir / f"audit_{bucket}.time"
    cmd = [
        "systemd-run", "--user", "--scope", "-q",
        f"-p", f"MemoryHigh={mem_high}",
        f"-p", f"MemoryMax={mem_max}",
        "-p", "MemorySwapMax=0",
        "/usr/bin/time", "-q", "-o", str(time_file), "-f", "%x\t%e\t%M\t%W",
        lean_bin, "-j1", "-M7000", "-DElab.async=false", str(audit_file),
    ]
    with out_file.open("w") as fh:
        res = subprocess.run(cmd, stdout=fh, stderr=subprocess.STDOUT, env=env)
    text = out_file.read_text()
    if res.returncode != 0:
        raise SystemExit(f"Audit bucket {bucket} failed (exit={res.returncode}):\n{text[-2000:]}")
    reported: dict[str, set[str]] = {}
    for name, ax_str in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        reported[name] = {a.strip() for a in ax_str.split(",") if a.strip()}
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
    for msg in failures:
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
REMAINING=$((TOTAL - DONE - FAILED))
STATUS="done"
if ((FAILED != 0)) || [[ "$AXIOMS_OK" == "no" ]]; then
  STATUS="failed"
fi

SUMMARY_LINE="total: $TOTAL | done: $DONE | failed: $FAILED | blocked: 0 | remaining: $REMAINING | headlines: $HEADLINES_OK/$HEADLINES_TOTAL | axioms_ok: $AXIOMS_OK | elapsed_s: $ELAPSED_S | max_rss_KiB: $MAX_RSS | swaps: $TOTAL_SWAPS"

cat > "$WORK/SUMMARY.txt" <<EOF
updated_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)
status: $STATUS
elapsed_s: $ELAPSED_S
max_rss_KiB: $MAX_RSS
swaps: $TOTAL_SWAPS
axioms_ok: $AXIOMS_OK
$SUMMARY_LINE
EOF

echo "$SUMMARY_LINE"
[[ "$STATUS" == "done" ]]
