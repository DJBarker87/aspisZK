#!/usr/bin/env bash
# Combined runtime, CPI, upgrade, stack, and CU gates for V2-PIN-10-POOL on BUILD_HOST.
# Every build and LiteSVM run executes in release mode inside an individual capped scope
# (MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, -j2, zero swaps).
#
# Usage: run_gates.sh WORK_DIR [STEP...]
# Default steps: cpi_caller harness cpi negative probes worst_cu upgrade_nolimits matrix stack cuceil
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

W=$(realpath "$1"); shift
if [[ $# -eq 0 ]]; then
  STEPS=(cpi_caller harness cpi negative probes worst_cu upgrade_nolimits matrix stack cuceil)
else
  STEPS=("$@")
fi

export PATH="$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH"
KIT="$W/kit/docs/v2-128"
PIN9_ELF_DIR="$W/../pin10.work/elf-pin9"
POOL_ELF="$W/out/pool_cgu1_r1/aspis_pool.so"
VER_ELF="$W/out/verifier_n/aspis_r1_cost_probe_program.so"
NOOP_ELF="$PIN9_ELF_DIR/spl_noop.so"
BADRET_ELF="$PIN9_ELF_DIR/bad_ret_verifier.so"
PIN9_POOL_ELF="$PIN9_ELF_DIR/aspis_pool.so"

mkdir -p "$W/logs" "$W/evidence"
RUNS="$W/logs/runs.tsv"
if [[ ! -f "$RUNS" ]]; then
  printf 'step\texit\twall_s\tpeak_rss_kib\tswaps\n' > "$RUNS"
fi

cap_run() {
  local tag=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$W/logs/$tag.time" "$@" >"$W/logs/$tag.log" 2>&1
  local rc=$?
  printf '%s\t%s\n' "$tag" "$(tail -n 1 "$W/logs/$tag.time")" >> "$RUNS"
  echo "$tag $(tail -n 1 "$W/logs/$tag.time")"
  return $rc
}

HBIN="$W/harness-target/release"

for step in "${STEPS[@]}"; do
  case "$step" in
    cpi_caller)
      rm -rf "$W/src-cpi-caller" "$W/out/cpi_caller" "$W/tgt/cpi_caller"
      cp -a "$W/src-pin10pool" "$W/src-cpi-caller"
      cp -a "$KIT/pin10pool/cpi_caller" "$W/src-cpi-caller/programs/aspis-cpi-caller"
      python3 -B - "$W/src-cpi-caller/Cargo.toml" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
s = p.read_text()
old = '    "programs/aspis-upload",'
new = '    "programs/aspis-upload",\n    "programs/aspis-cpi-caller",'
assert s.count(old) == 1
p.write_text(s.replace(old, new, 1))
PY
      mkdir -p "$W/out/cpi_caller"
      (
        cd "$W/src-cpi-caller"
        export CARGO_TARGET_DIR="$W/tgt/cpi_caller"
        cap_run sbf_cpi_caller cargo-build-sbf \
          --manifest-path programs/aspis-cpi-caller/Cargo.toml \
          --sbf-out-dir "$W/out/cpi_caller" \
          --tools-version v1.57 --arch v3 --offline -j 2
      )
      rm -rf "$W/tgt/cpi_caller" "$W/src-cpi-caller"
      sha256sum "$W/out/cpi_caller/aspis_cpi_caller.so"
      ;;

    harness)
      if [[ ! -d "$W/harness" ]]; then
        cp -a "$W/../poolcap.work/harness" "$W/harness"
      fi
      if [[ ! -d "$W/harness-target" ]]; then
        cp -a "$W/../pin10.work/harness-target" "$W/harness-target"
      fi
      B="$W/harness/stage/proofs/emission/r1-cost-probe/src/bin"
      cp "$KIT/pin10pool/v2_pin10pool_cpi.rs" "$B/v2_pin10pool_cpi.rs"
      cp "$KIT/swapgates/v2_pin9_cuceil.rs" "$B/v2_pin9_cuceil.rs"
      python3 -B "$KIT/poolcap/make_cap_negative.py" "$B/v2_pin6_negative.rs" "$B/v2_poolcap_negative.rs"
      python3 -B "$KIT/poolcap/make_cap_matrix.py" "$B/v2_pin6_lifecycle_matrix.rs" "$B/v2_poolcap_matrix.rs"
      python3 -B "$KIT/pin10pool/patch_pin10pool_harnesses.py" \
        "$B/v2_pin6_probes.rs" "$KIT/swapgates/v2_swap_stack_probe.rs" "$KIT/swapgates/v2_swap_upgrade.rs" "$B"
      (
        cd "$W/harness/stage/proofs/emission/r1-cost-probe"
        export CARGO_TARGET_DIR="$W/harness-target"
        FEAT="r1p-check,aspis-r1-cost-probe/deterministic-test-seed,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-binary-copy-weights-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-copy-pattern-basis-audit,aspis-statement/pool-v1-pair-forest-copy-selector-tensor-basis-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-packed-digest-audit,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit"
        cap_run build_harness cargo build --release --offline --locked -j 2 --features "$FEAT" \
          --bin v2_pin10pool_cpi \
          --bin v2_poolcap_negative \
          --bin v2_poolcap_matrix \
          --bin v2_pin10pool_probes \
          --bin v2_pin6_probes \
          --bin v2_pin6_worst_cu \
          --bin v2_pin10pool_upgrade \
          --bin v2_pin10pool_stack_probe \
          --bin v2_pin9_cuceil
      )
      ;;

    cpi)
      mkdir -p "$W/cache-cpi"
      cap_run cpi_gate "$HBIN/v2_pin10pool_cpi" \
        "$POOL_ELF" "$W/out/cpi_caller/aspis_cpi_caller.so" "$VER_ELF" "$NOOP_ELF" \
        "$W/evidence/cpi_gate.json" "$W/cache-cpi"
      tail -n 3 "$W/logs/cpi_gate.log"
      ;;

    negative)
      rm -rf "$W/cache-neg"
      cp -a "$W/../pin10.work/cache-neg" "$W/cache-neg"
      cap_run negative_249 "$HBIN/v2_poolcap_negative" \
        "$POOL_ELF" "$NOOP_ELF" "$BADRET_ELF" "$VER_ELF" \
        "$W/evidence/negative_pin10pool.json" "$W/cache-neg"
      tail -n 3 "$W/logs/negative_249.log"
      ;;

    probes)
      cap_run probes_pin9 "$HBIN/v2_pin6_probes" worst \
        "$PIN9_POOL_ELF" "$VER_ELF" "$NOOP_ELF" "$W/evidence/probes_pin9.json"
      cap_run probes_pin10pool "$HBIN/v2_pin10pool_probes" worst \
        "$POOL_ELF" "$VER_ELF" "$NOOP_ELF" "$W/evidence/probes_pin10pool.json"
      ;;

    worst_cu)
      cap_run worst_cu_pin9 "$HBIN/v2_pin6_worst_cu" \
        "$PIN9_POOL_ELF" "$VER_ELF" "$NOOP_ELF" "$W/evidence/worst_cu_pin9.json" 1500000
      cap_run worst_cu_pin10pool "$HBIN/v2_pin6_worst_cu" \
        "$POOL_ELF" "$VER_ELF" "$NOOP_ELF" "$W/evidence/worst_cu_pin10pool.json" 1500000
      ;;

    upgrade_nolimits)
      mkdir -p "$W/cache-upg"
      cap_run upgrade_nolimits "$HBIN/v2_pin10pool_upgrade" \
        "$PIN9_POOL_ELF" "$POOL_ELF" "$VER_ELF" "$NOOP_ELF" \
        "$W/evidence/upgrade_nolimits.json" "$W/cache-upg"
      tail -n 5 "$W/logs/upgrade_nolimits.log"
      ;;

    matrix)
      for b in 241 254; do
        mkdir -p "$W/cache-mf-$b" "$W/cache-mu-$b"
        cap_run "matrix_fresh_$b" env REG=2 BUMP="$b" CAP_MODE=fresh \
          "$HBIN/v2_poolcap_matrix" "$POOL_ELF" "$VER_ELF" "$NOOP_ELF" \
          "$W/evidence/matrix_fresh_$b.json" "$W/cache-mf-$b"
        cap_run "matrix_upgrade_$b" env REG=2 BUMP="$b" CAP_MODE=upgrade CAP_ELF="$POOL_ELF" \
          "$HBIN/v2_poolcap_matrix" "$PIN9_POOL_ELF" "$VER_ELF" "$NOOP_ELF" \
          "$W/evidence/matrix_upgrade_$b.json" "$W/cache-mu-$b"
      done
      ;;

    stack)
      rm -rf "$W/trace-stack"
      mkdir -p "$W/trace-stack/live"
      cap_run stack_pin10pool env SBF_TRACE_DIR="$W/trace-stack/live" \
        "$HBIN/v2_pin10pool_stack_probe" "$POOL_ELF" "$W/evidence/stack_pin10pool.json" "$W/trace-stack"
      # Static frame scan + unstripped linked-symbol check using platform-tools llvm-objdump
      PT="$HOME/.cache/solana/v1.57/platform-tools/llvm/bin/llvm-objdump"
      python3 -B - "$PT" "$POOL_ELF" "$W/logs/sbf_pool_cgu1_r1.log" "$W/evidence/static_frames.json" <<'PY'
import json, re, subprocess, sys
pt, elf, log_path, out_path = sys.argv[1:]
syms = subprocess.check_output([pt, "-t", "--demangle", elf], text=True)
text_fns = [l for l in syms.splitlines() if " .text " in l and " F " in l]
r0_hits = [l for l in text_fns if "aspis_core::r0" in l or "trace_v4::build_spend_trace_v4" in l]
dis = subprocess.check_output([pt, "-d", "--demangle", elf], text=True)
cur_fn = None
max_off = {}
for line in dis.splitlines():
    m = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
    if m:
        cur_fn = m.group(1)
        max_off.setdefault(cur_fn, 0)
    elif cur_fn:
        for om in re.finditer(r"r10\s*-\s*(0x[0-9a-f]+|\d+)", line):
            v = int(om.group(1), 0)
            if v > max_off[cur_fn]:
                max_off[cur_fn] = v
top10 = sorted(max_off.items(), key=lambda kv: kv[1], reverse=True)[:10]
over_4096 = [(k, v) for k, v in max_off.items() if v > 4096]
diags = [l.strip() for l in open(log_path) if "overflows the maximum allowed frame space" in l]
res = {
    "linked_text_functions": len(text_fns),
    "legacy_r0_or_trace_v4_linked": len(r0_hits),
    "compiler_frame_diags": len(diags),
    "linked_functions_over_4096": len(over_4096),
    "largest_linked_frame_bytes": top10[0][1] if top10 else 0,
    "largest_linked_frame_fn": top10[0][0] if top10 else "",
    "top10_linked_frames": [{"fn": k, "max_r10_offset": v} for k, v in top10],
}
with open(out_path, "w") as fh:
    json.dump(res, fh, indent=2)
print("STATIC FRAMES:", json.dumps({k: v for k, v in res.items() if k != "top10_linked_frames"}))
PY
      ;;

    cuceil)
      mkdir -p "$W/trace-cuceil"
      cap_run cuceil9_pin10pool "$HBIN/v2_pin9_cuceil" \
        "$POOL_ELF" "$VER_ELF" "$NOOP_ELF" "$W/evidence/cuceil9_pin10pool.json" "$W/trace-cuceil"
      ;;

    *)
      echo "unknown step: $step" >&2; exit 2
      ;;
  esac
done
