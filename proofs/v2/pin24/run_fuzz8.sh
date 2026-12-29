#!/usr/bin/env bash
# Build and run the V2-PIN-8 LiteSVM conformance and mutation suite (FUZZ6 ported to PIN-8)
# in a capped systemd scope with swap disabled, against the four pinned V2-PIN-8 ELFs.
#
# usage: run_fuzz8.sh WORKSPACE_DIR REPO_V2_DIR [OUT_JSON]
set -euo pipefail

W=$(realpath "${1:?specify isolated V2-PIN-8 workspace directory}")
V=$(realpath "${2:?specify docs/v2-128 directory}")
OUT_JSON=${3:-"$W/evidence/fuzz8.json"}
mkdir -p "$W/logs" "$(dirname "$OUT_JSON")" "$W/cache-fuzz" "$W/conformance"

python3 -B - "$V" "$W" <<'PY'
import csv, hashlib, sys
from pathlib import Path

v = Path(sys.argv[1])
w = Path(sys.argv[2])

def pins(path):
    with path.open() as f:
        return {row["artifact"]: row["sha256"] for row in csv.DictReader(f, delimiter="\t")}

old = pins(v / "pin18/pin18-elf.tsv")
new = pins(v / "pin24/receipts/pin24-elf.tsv")

for program, digest in new.items():
    actual = hashlib.sha256((w / "elf" / program).read_bytes()).hexdigest()
    assert actual == digest, f"{program}: {actual} != {digest}"

src = (v / "fuzz6/v2_pin6_fuzz6.rs").read_text()
for program, digest in new.items():
    assert src.count(old[program]) == 1, f"missing PIN-6 digest for {program}"
    src = src.replace(old[program], digest)

src = src.replace("V2-PIN-6", "V2-PIN-8").replace("pin18/pin18", "pin24/pin24")
# Update PROFILE and RELEASE constants to V2-PIN-8 salted bindings.
sys.path.insert(0, str(v / "pin24"))
import overlay as ov
old_prof = f"const PROFILE: [u8; 32] = {ov.fmt_u8_32(ov.PIN5_SALTED_PROFILE)};"
old_rel = f"const RELEASE: [u8; 32] = {ov.fmt_u8_32(ov.PIN5_SALTED_RELEASE)};"
new_prof = f"const PROFILE: [u8; 32] = {ov.fmt_u8_32(ov.PIN8_SALTED_PROFILE)};"
new_rel = f"const RELEASE: [u8; 32] = {ov.fmt_u8_32(ov.PIN8_SALTED_RELEASE)};"
assert src.count(old_prof) == 1, "missing PIN5 PROFILE"
assert src.count(old_rel) == 1, "missing PIN5 RELEASE"
src = src.replace(old_prof, new_prof, 1).replace(old_rel, new_rel, 1)
src = src.replace(
    "derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24, derive_owner_key_24,",
    "derive_auth_key_24, derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24, split_owner,",
)

helper = """
fn fuzz_auth_secret(nk: &Digest24) -> Digest24 {
    let mut sk = *nk;
    sk[0] = M31((sk[0].0 + 1) % P);
    sk
}

fn fuzz_owner(nk: &Digest24) -> Digest24 {
    split_owner(&derive_auth_key_24(&fuzz_auth_secret(nk)), nk)
}
"""
anchor = "struct DepositedNote {"
assert src.count(anchor) == 1
src = src.replace(anchor, helper + "\n" + anchor, 1)
src = src.replace("derive_owner_key_24(", "fuzz_owner(")
assert src.count("nullifier_key: note.nk,") == 1
src = src.replace(
    "nullifier_key: note.nk,",
    "auth_secret: fuzz_auth_secret(&note.nk),\n            nullifier_key: note.nk,",
    1,
)
assert src.count("nullifier_key: nk,") == 1
src = src.replace(
    "nullifier_key: nk,",
    "auth_secret: fuzz_auth_secret(&nk),\n            nullifier_key: nk,",
    1,
)

dst = w / "harness/stage/proofs/emission/r1-cost-probe/src/bin/v2_pin8_fuzz6.rs"
dst.write_text(src)
print(f"wrote {dst} ({len(src)} bytes)")
PY

scope() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"
}

export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$W/harness-target"
export RAYON_NUM_THREADS=2

echo "Building v2_pin8_fuzz6 (release, offline, locked, -j2)..."
(
  cd "$W/harness/stage/proofs/emission/r1-cost-probe"
  scope /usr/bin/time -f "%x %e %M %W" -o "$W/logs/build_fuzz8.time" \
    cargo build --release --offline --locked -j 2 \
      --features r1p-check,aspis-r1-cost-probe/deterministic-test-seed,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-binary-copy-weights-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-copy-pattern-basis-audit,aspis-statement/pool-v1-pair-forest-copy-selector-tensor-basis-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-packed-digest-audit,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit \
      --bin v2_pin8_fuzz6 >"$W/logs/build_fuzz8.log" 2>&1
)
echo "Build time (exit wall_s max_rss_kib swaps): $(cat "$W/logs/build_fuzz8.time")"

echo "Running v2_pin8_fuzz6 in LiteSVM..."
scope /usr/bin/time -f "%x %e %M %W" -o "$W/logs/run_fuzz8.time" \
  "$W/harness-target/release/v2_pin8_fuzz6" \
    "$W/elf/aspis_pool.so" \
    "$W/elf/aspis_r1_cost_probe_program.so" \
    "$W/elf/aspis_registry.so" \
    "$W/elf/aspis_upload.so" \
    "$W/elf/spl_noop.so" \
    "$OUT_JSON" \
    "$W/cache-fuzz" >"$W/logs/run_fuzz8.log" 2>&1
echo "Run time (exit wall_s max_rss_kib swaps): $(cat "$W/logs/run_fuzz8.time")"
tail -20 "$W/logs/run_fuzz8.log"
