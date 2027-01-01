#!/usr/bin/env bash
set -euo pipefail

REPO="${1:-.}"
WORK_DIR="${2:-}"

python3 - "$REPO" "$WORK_DIR" <<'PY'
import csv, hashlib, json, pathlib, subprocess, sys

repo = pathlib.Path(sys.argv[1]).resolve()
work = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 and sys.argv[2] else None
rc = repo / "docs/v2-128/pin10rc"
rec = rc / "receipts"
doc = (repo / "docs/v2-128/V2-PIN-10.md").read_text()

def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read_tsv(p: pathlib.Path):
    with p.open() as fh:
        return list(csv.DictReader(fh, delimiter="\t"))

# 1. Vendored published solmath-fields 0.1.0 manifest check
vendor_script = repo / "docs/v2-128/swapgates/check_solmath_vendor.py"
res = subprocess.run([sys.executable, str(vendor_script),
                      "--vendor-dir", str(repo / "crates/solmath-fields"),
                      "--manifest", str(repo / "docs/v2-128/swapgates/solmath-fields-vendor.sha256")],
                     capture_output=True, text=True)
if res.returncode != 0:
    sys.exit(f"FAIL: check_solmath_vendor.py:\n{res.stdout}\n{res.stderr}")
print("[OK] vendored crates/solmath-fields manifest matches published 0.1.0 (a32d0b97f0b)")

# 2. Cross-check ELF receipts and dual-source / clean-rebuild identity
elfs = {r["target"]: r for r in read_tsv(rec / "elf-sha256.tsv")}
assert elfs["pool_profile_n_vendored"]["sha256"] == elfs["pool_profile_n_registry"]["sha256"], "Pool dual-source ELF mismatch"
assert elfs["pool_profile_n_vendored"]["frame_diags"] == "0", "Profile N Pool must have 0 frame diags"
assert elfs["verifier_vercrate_registry_v1"]["sha256"] == elfs["verifier_vercrate_registry_v2"]["sha256"], "Verifier rebuild mismatch"
assert elfs["verifier_vercrate_registry_v1"]["frame_diags"] == "0", "Verifier must have 0 frame diags"

pin10pool_elfs = (repo / "docs/v2-128/pin10pool/receipts/elfs.tsv").read_text()
assert elfs["registry_n"]["sha256"] in pin10pool_elfs, "Registry ELF differs from PIN-9/PIN-10-POOL receipt"
assert elfs["upload_n"]["sha256"] in pin10pool_elfs, "Upload ELF differs from PIN-9/PIN-10-POOL receipt"

for key in ["pool_profile_n_vendored", "verifier_vercrate_registry_v1", "registry_n", "upload_n", "cpi_caller"]:
    assert elfs[key]["sha256"] in doc, f"V2-PIN-10.md missing ELF hash for {key}"
print(f"[OK] all {len(elfs)} ELF receipt entries consistent with PIN-9 and V2-PIN-10.md")

# 3. Cross-check translation receipts and published .crate metadata
emits = {(r["crate"], r["file"]): r for r in read_tsv(rec / "emit-sha256.tsv")}
for (crate, fn), row in emits.items():
    assert row["sha256"] in doc, f"V2-PIN-10.md missing translation hash for {crate} {fn}"

crate_kv = {r["field"]: r["value"] for r in read_tsv(rec / "solmath-crate.tsv")}
assert crate_kv["published_crate_sha256"] == "82e8b2e649f44a09b300e1d8be231cfe089b2b5edb6491635fe6ef9941e4f354"
assert crate_kv["published_crate_sha256"] in doc, "V2-PIN-10.md missing published .crate sha256"
assert crate_kv["pool_elf_vendored_sha256"] == elfs["pool_profile_n_vendored"]["sha256"]
assert crate_kv["pool_elf_registry_sha256"] == elfs["pool_profile_n_registry"]["sha256"]
assert crate_kv["verifier_elf_registry_sha256"] == elfs["verifier_vercrate_registry_v1"]["sha256"]
print(f"[OK] all {len(emits)} translation receipt entries and published 0.1.0 .crate checksum verified")

# 4. Verify all final gate runs exited 0 with 0 swaps
gates = read_tsv(rec / "gates-runs.tsv")
for row in gates:
    assert row["exit"] == "0", f"Non-zero exit in gates-runs.tsv: {row}"
    assert row["swaps"] == "0", f"Non-zero swaps in gates-runs.tsv: {row}"
print(f"[OK] gates-runs.tsv: {len(gates)} entries, all exit=0, swaps=0")

# 5. Verify cuceil summary.json ceilings match V2-PIN-10.md
csum = json.loads((rec / "summary.json").read_text())
assert csum["verifier_elf_sha256"] == elfs["verifier_vercrate_registry_v1"]["sha256"]
assert csum["all_strict_pass"] is True
for k, v in csum["ceilings"].items():
    assert f"{v:,}" in doc, f"V2-PIN-10.md missing cuceil value {k}={v:,}"
print("[OK] final summary.json ceilings match V2-PIN-10.md")

# 6. Verify complete clean-room replay receipts and axioms audit
sel_rows = read_tsv(rc / "SELECTION-PIN10.tsv")
run_rows = read_tsv(rec / "runs-pin10.tsv")
assert len(sel_rows) == 3277, f"Expected 3277 selection rows, got {len(sel_rows)}"
assert len(run_rows) == 3282, f"Expected 3282 replay receipt rows (3277 + 5 audits), got {len(run_rows)}"
run_map = {(r["package"], r["module"]): r for r in run_rows}
for s in sel_rows:
    r = run_map[(s["package"], s["module"])]
    assert r["source_sha256"] == s["sha256"], f"Replay digest mismatch for {s['package']}:{s['module']}"
for r in run_rows:
    assert r["exit"] == "0" and r["swap"] == "0", f"Failed or swapped replay receipt: {r}"
    assert int(r["peak_rss_kib"]) < 8 * 1024 * 1024, f"RSS exceeded 8 GiB cap: {r}"

baseline_rows = read_tsv(repo / "docs/v2-128/auditfix/axioms-pin6.tsv")
allowed = frozenset(a.strip() for row in baseline_rows for a in row["axioms"].split(",") if a.strip())
assert len(allowed) == 86
ax_rows = read_tsv(rec / "axioms-pin10.tsv")
assert len(ax_rows) == 283, f"Expected 283 audited declarations, got {len(ax_rows)}"
used = set()
forbidden = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
for row in ax_rows:
    axs = {a.strip() for a in row["axioms"].split(",") if a.strip()}
    assert not (axs & forbidden), f"Forbidden axiom in {row['theorem']}: {axs & forbidden}"
    assert axs <= allowed, f"Extra axiom in {row['theorem']}: {sorted(axs - allowed)}"
    used |= axs
assert len(used) == 86, f"Expected 86 baseline axioms used, got {len(used)}"
diff_rows = read_tsv(rec / "axioms-pin10-vs-pin9-diff.tsv")
assert len(diff_rows) == 0, f"Unexpected axiom diffs vs PIN-9: {diff_rows}"
print("[OK] clean-room replay (3277 selection + 5 audits = 3282/3282 exit=0, swap=0) and axioms audit (283 decls, 86/86 baseline, 0 diffs vs PIN-9)")

# 7. Verify required scripts and ported Lean files exist
required = [
    rc / "build_pool_dual.sh",
    rc / "verify_published_crate.sh",
    rc / "replay_pin10.py",
    rc / "collect_pin10.py",
    rc / "AuditPin10.lean",
    rc / "AuditSolmath10.lean",
    rc / "SELECTION-PIN10.tsv",
    repo / "docs/v2-128/vercrate/build_verifier_dual.sh",
    repo / "docs/v2-128/vercrate/verify_published_crate_verifier.sh",
    rc / "lean/complete9/RevSemanticNK9.lean",
    rc / "lean/complete9/RevPrepNK9.lean",
    rc / "lean/complete9/RevFinalNK9.lean",
    rc / "lean/complete9/TopReverseNK9.lean",
    rc / "lean/complete9/OracleRevNK9.lean",
    rc / "lean/complete9/PoolSettleNK9.lean",
    rc / "lean/nkrefine/PoolCodeNK.lean",
]
for p in required:
    assert p.exists(), f"Missing required file: {p}"
print(f"[OK] all {len(required)} required scripts, manifests, and ported Lean files present")

# 8. Optional on-disk BUILD_WORK artifact check
if work is not None:
    disk_checks = [
        (work / "final-reg/solmath-fields-0.1.0.crate", crate_kv["published_crate_sha256"]),
        (work / "final-reg/pool-reg/elf/aspis_pool.so", elfs["pool_profile_n_registry"]["sha256"]),
        (work / "final-reg/pool-reg2/elf/aspis_pool.so", elfs["pool_profile_n_registry"]["sha256"]),
        (work / "final-reg/verifier-reg/elf/aspis_r1_cost_probe_program.so", elfs["verifier_vercrate_registry_v1"]["sha256"]),
        (work / "final-reg/verifier-reg2/elf/aspis_r1_cost_probe_program.so", elfs["verifier_vercrate_registry_v2"]["sha256"]),
        (work / "cand/out/registry_n/aspis_registry.so", elfs["registry_n"]["sha256"]),
        (work / "cand/out/upload_n/aspis_upload.so", elfs["upload_n"]["sha256"]),
        (work / "final-reg/pool-reg/emit-pool-registry/raw/AspisV2Pool/Types.lean", emits[("AspisV2Pool_registry", "AspisV2Pool/Types.lean")]["sha256"]),
        (work / "final-reg/pool-reg/emit-pool-registry/raw/AspisV2Pool/Funs.lean", emits[("AspisV2Pool_registry", "AspisV2Pool/Funs.lean")]["sha256"]),
        (work / "final-reg/verifier-reg/emit-verifier-registry/raw/AspisV2/Types.lean", emits[("AspisV2_verifier", "AspisV2/Types.lean")]["sha256"]),
        (work / "final-reg/verifier-reg/emit-verifier-registry/raw/AspisV2/Funs.lean", emits[("AspisV2_verifier", "AspisV2/Funs.lean")]["sha256"]),
    ]
    for p, expected in disk_checks:
        actual = sha256_file(p)
        assert actual == expected, f"On-disk hash mismatch for {p}: got {actual}, expected {expected}"
    print(f"[OK] all {len(disk_checks)} on-disk BUILD_WORK artifacts match pinned hashes byte for byte")

print("PIN_CHECK10: PASS")
PY
