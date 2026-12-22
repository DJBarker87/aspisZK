#!/usr/bin/env bash
# Reproduce the V2-PIN-5 canonical-vs-deployed verifier ELF byte-diff check.
#
# Reconstructs a clean V2-PIN-5 verifier-pool tree from pinned base commit
# 43efee80665356da7e07ca4cbb9617f7f1f01cbc, builds the canonical sBPFv3 ELF
# with ASPIS_R1_POOL_PROGRAM_ID and ASPIS_R1_REGISTRY_PROGRAM_ID unset inside
# a capped systemd user scope, dumps the deployed verifier from RPC via
# `solana program dump` (read-only), and verifies that every differing byte
# belongs to the four 32-byte program-ID statics in .rodata:
#   - r1_pool_adapter::AUDIT_POOL_PROGRAM
#   - r1_pool_adapter::AUDIT_REGISTRY_PROGRAM
#   - r1_pool_adapter_w24::AUDIT_POOL_PROGRAM_W24
#   - r1_pool_adapter_w24::AUDIT_REGISTRY_PROGRAM_W24
#
# It then performs an incremental rebuild with ASPIS_R1_POOL_PROGRAM_ID and
# ASPIS_R1_REGISTRY_PROGRAM_ID set to the target addresses and checks that the
# resulting ELF matches the dumped binary SHA-256 bit for bit.
#
# Usage:
#   bash docs/v2-128/devnet5/check_id_binding.sh [options]
#
# Options:
#   --verifier <PUBKEY>       Deployed verifier program ID (default: devnet5)
#   --pool <PUBKEY>           Bound pool program ID (default: devnet5)
#   --registry <PUBKEY>       Bound registry program ID (default: devnet5)
#   --rpc-url <URL>           Solana RPC URL (default: https://api.devnet.solana.com)
#   --dumped-elf <PATH>       Use an existing dumped ELF instead of calling RPC
#   --work-dir <DIR>          Fresh scratch directory (default: mktemp)
#   --tools-version <VER>     cargo-build-sbf platform-tools version (default: v1.57)
#   --jobs <N>                Cargo parallel jobs (default: 3)
#   --skip-id-bound-rebuild   Skip the incremental ID-bound rebuild check
#   --keep-build              Retain the scratch directory on exit
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

script_dir=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$script_dir/.." && pwd)

VERIFIER_ID="GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp"
POOL_ID="E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e"
REGISTRY_ID="9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP"
RPC_URL="https://api.devnet.solana.com"
DUMPED_ELF=""
WORK_DIR=""
TOOLS_VERSION="v1.57"
JOBS="3"
VERIFY_ID_BOUND=1
KEEP_BUILD=0
CREATED_WORK_DIR=0

while [[ $# -gt 0 ]]; do
    case "$1" in
        --verifier) VERIFIER_ID="${2:?}"; shift 2 ;;
        --pool) POOL_ID="${2:?}"; shift 2 ;;
        --registry) REGISTRY_ID="${2:?}"; shift 2 ;;
        --rpc-url) RPC_URL="${2:?}"; shift 2 ;;
        --dumped-elf) DUMPED_ELF="${2:?}"; shift 2 ;;
        --work-dir) WORK_DIR="${2:?}"; shift 2 ;;
        --tools-version) TOOLS_VERSION="${2:?}"; shift 2 ;;
        --jobs) JOBS="${2:?}"; shift 2 ;;
        --skip-id-bound-rebuild) VERIFY_ID_BOUND=0; shift ;;
        --keep-build) KEEP_BUILD=1; shift ;;
        -h|--help)
            sed -n '2,32p' "$0" | sed 's/^# \{0,1\}//'
            exit 0
            ;;
        *)
            echo "Unknown option: $1" >&2
            exit 2
            ;;
    esac
done

for cmd in cargo-build-sbf python3 readelf sha256sum; do
    if ! command -v "$cmd" >/dev/null 2>&1; then
        echo "Missing required tool: $cmd" >&2
        exit 1
    fi
done
if [[ -z "$DUMPED_ELF" ]] && ! command -v solana >/dev/null 2>&1; then
    echo "Missing required tool: solana (or pass --dumped-elf)" >&2
    exit 1
fi

if [[ -z "$WORK_DIR" ]]; then
    WORK_DIR=$(mktemp -d "${TMPDIR:-/tmp}/aspis-idbind.XXXXXX")
    CREATED_WORK_DIR=1
else
    mkdir -p "$WORK_DIR"
    WORK_DIR=$(cd "$WORK_DIR" && pwd)
fi

cleanup() {
    if [[ "$KEEP_BUILD" -eq 0 && "$CREATED_WORK_DIR" -eq 1 ]]; then
        rm -rf "$WORK_DIR"
    elif [[ "$KEEP_BUILD" -eq 0 ]]; then
        rm -rf "$WORK_DIR/sbf-target" "$WORK_DIR/tree"
    fi
}
trap cleanup EXIT

run_capped() {
    local label=$1
    shift
    if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope true >/dev/null 2>&1; then
        systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
            /usr/bin/time -f '%x\t%e\t%M\t%W' -o "$WORK_DIR/logs/$label.time" "$@" \
            >"$WORK_DIR/logs/$label.log" 2>&1 || {
                local status=$?
                tail -n 30 "$WORK_DIR/logs/$label.log" >&2 || true
                return "$status"
            }
        printf '[%s] exit\twall_s\tmax_rss_kib\tswaps = %s\n' "$label" "$(cat "$WORK_DIR/logs/$label.time")"
    else
        echo "[$label] warning: systemd-run --user scope unavailable; running uncapped" >&2
        "$@" >"$WORK_DIR/logs/$label.log" 2>&1 || {
            local status=$?
            tail -n 30 "$WORK_DIR/logs/$label.log" >&2 || true
            return "$status"
        }
    fi
}

mkdir -p "$WORK_DIR/logs" "$WORK_DIR/sbf-target" "$WORK_DIR/sbf-out-canonical"

# 1. Obtain the deployed verifier binary (read-only RPC dump or supplied path).
if [[ -n "$DUMPED_ELF" ]]; then
    cp "$DUMPED_ELF" "$WORK_DIR/deployed.so"
    echo "[dump] using supplied ELF: $DUMPED_ELF"
else
    echo "[dump] dumping $VERIFIER_ID from $RPC_URL"
    solana -u "$RPC_URL" program dump "$VERIFIER_ID" "$WORK_DIR/deployed.so"
fi

# 2. Reconstruct a clean V2-PIN-5 verifier-pool tree from the pinned base commit.
echo "[prepare] reconstructing V2-PIN-5 tree from pinned base commit"
bash "$v2root/pin5/prepare_v2_pin5.sh" "$WORK_DIR/tree" >"$WORK_DIR/logs/prepare.log" 2>&1

# 3. Read pinned canonical verifier hash and byte length from pin5-elf.tsv.
read -r PIN_BYTES PIN_SHA < <(
    awk -F'\t' '$1 == "verifier" { print $3, $2 }' "$v2root/pin5/pin5-elf.tsv"
)
if [[ -z "${PIN_SHA:-}" || -z "${PIN_BYTES:-}" ]]; then
    echo "Failed to read canonical verifier pin from pin5/pin5-elf.tsv" >&2
    exit 1
fi

# 4. Build the canonical verifier ELF (both program-ID env vars explicitly unset).
export CARGO_TARGET_DIR="$WORK_DIR/sbf-target"
unset ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID \
    RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS

(
    cd "$WORK_DIR/tree/source"
    run_capped canonical \
        cargo-build-sbf \
            --manifest-path programs/r1-cost-probe/Cargo.toml \
            --sbf-out-dir "$WORK_DIR/sbf-out-canonical" \
            --tools-version "$TOOLS_VERSION" --arch v3 --offline \
            --features aspis -- --locked -j "$JOBS"
)

CANON_SO="$WORK_DIR/sbf-out-canonical/aspis_r1_cost_probe_program.so"
UNSTRIPPED_SO="$WORK_DIR/sbf-target/sbpfv3-solana-solana/release/aspis_r1_cost_probe_program.so"
CANON_SHA=$(sha256sum "$CANON_SO" | awk '{print $1}')
CANON_BYTES=$(wc -c < "$CANON_SO" | tr -d ' ')
echo "[canonical] bytes=$CANON_BYTES sha256=$CANON_SHA"
if [[ "$CANON_SHA" != "$PIN_SHA" || "$CANON_BYTES" != "$PIN_BYTES" ]]; then
    echo "ERROR: canonical rebuild mismatch (expected $PIN_BYTES bytes / $PIN_SHA)" >&2
    exit 1
fi

# 5. Locate the four static symbols in the unstripped ELF and byte-diff canonical vs deployed.
readelf -SW "$CANON_SO" >"$WORK_DIR/logs/canonical.sections"
readelf -sW "$UNSTRIPPED_SO" >"$WORK_DIR/logs/canonical.symbols"

python3 - "$CANON_SO" "$WORK_DIR/deployed.so" \
    "$WORK_DIR/logs/canonical.sections" "$WORK_DIR/logs/canonical.symbols" \
    "$POOL_ID" "$REGISTRY_ID" <<'PY'
import hashlib
import pathlib
import re
import sys

canon_path, dep_path, sec_path, sym_path, pool_b58, reg_b58 = sys.argv[1:7]

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58decode(s: str) -> bytes:
    n = 0
    for ch in s:
        if ch not in B58:
            raise SystemExit(f"Invalid base58 character {ch!r} in {s!r}")
        n = n * 58 + B58.index(ch)
    pad = len(s) - len(s.lstrip("1"))
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    out = b"\x00" * pad + raw
    if len(out) != 32:
        raise SystemExit(f"Expected 32 bytes for {s!r}, got {len(out)}")
    return out

pool_bytes = b58decode(pool_b58)
reg_bytes = b58decode(reg_b58)

# Parse .rodata and .text sections from `readelf -SW`.
sections = {}
for line in pathlib.Path(sec_path).read_text().splitlines():
    m = re.match(r"^\s*\[\s*\d+\]\s+(\.\S+)\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)", line)
    if m:
        name, addr, off, size = m.group(1), int(m.group(2), 16), int(m.group(3), 16), int(m.group(4), 16)
        sections[name] = (addr, off, size)

if ".rodata" not in sections or ".text" not in sections:
    raise SystemExit(f"Missing .rodata or .text in section table: {sections}")

ro_addr, ro_off, ro_size = sections[".rodata"]
tx_addr, tx_off, tx_size = sections[".text"]
print(f"[elf] .rodata vaddr=0x{ro_addr:x} off=0x{ro_off:x} size=0x{ro_size:x}")
print(f"[elf] .text   vaddr=0x{tx_addr:x} off=0x{tx_off:x} size=0x{tx_size:x}")

# Locate the four expected program-ID static symbols in .rodata.
wanted = {
    "r1_pool_adapter::AUDIT_POOL_PROGRAM": ("15r1_pool_adapter18AUDIT_POOL_PROGRAM", b"\x41" * 32, pool_bytes),
    "r1_pool_adapter::AUDIT_REGISTRY_PROGRAM": ("15r1_pool_adapter22AUDIT_REGISTRY_PROGRAM", b"\x44" * 32, reg_bytes),
    "r1_pool_adapter_w24::AUDIT_POOL_PROGRAM_W24": ("19r1_pool_adapter_w2422AUDIT_POOL_PROGRAM_W24", b"\x41" * 32, pool_bytes),
    "r1_pool_adapter_w24::AUDIT_REGISTRY_PROGRAM_W24": ("19r1_pool_adapter_w2426AUDIT_REGISTRY_PROGRAM_W24", b"\x44" * 32, reg_bytes),
}

sym_text = pathlib.Path(sym_path).read_text().splitlines()
slots = {}
expected_byte_map = {}

for label, (mangled_suffix, canon_val, dep_val) in wanted.items():
    matches = []
    for line in sym_text:
        parts = line.split()
        if len(parts) >= 8 and parts[7].endswith(mangled_suffix):
            matches.append((int(parts[1], 16), int(parts[2]), parts[7]))
    if len(matches) != 1:
        raise SystemExit(f"Expected exactly 1 symbol for {label}, found {matches}")
    vaddr, size, sym_name = matches[0]
    if size != 32:
        raise SystemExit(f"Expected 32-byte static for {label}, got {size}")
    if not (ro_addr <= vaddr and vaddr + size <= ro_addr + ro_size):
        raise SystemExit(f"Symbol {label} at 0x{vaddr:x} lies outside .rodata")
    foff = ro_off + (vaddr - ro_addr)
    slots[label] = (foff, vaddr - ro_addr, sym_name, canon_val, dep_val)
    for k in range(32):
        expected_byte_map[foff + k] = (canon_val[k], dep_val[k], label)

canon = pathlib.Path(canon_path).read_bytes()
dep = pathlib.Path(dep_path).read_bytes()
print(f"[diff] canonical len={len(canon)} sha256={hashlib.sha256(canon).hexdigest()}")
print(f"[diff] deployed  len={len(dep)} sha256={hashlib.sha256(dep).hexdigest()}")

if len(canon) != len(dep):
    raise SystemExit(f"LENGTH MISMATCH: canonical={len(canon)} deployed={len(dep)}")

diff_indices = [i for i in range(len(canon)) if canon[i] != dep[i]]
ranges = []
for i in diff_indices:
    if not ranges or i > ranges[-1][1] + 1:
        ranges.append([i, i])
    else:
        ranges[-1][1] = i

print(f"[diff] total differing bytes: {len(diff_indices)}")
for s, e in ranges:
    print(f"[diff] range [0x{s:x}, 0x{e+1:x}) ({e - s + 1} bytes)")
    print(f"       canonical: {canon[s:e+1].hex()}")
    print(f"       deployed : {dep[s:e+1].hex()}")

errors = []
for label, (foff, ro_rel, sym_name, canon_val, dep_val) in sorted(slots.items(), key=lambda kv: kv[1][0]):
    c_slice = canon[foff:foff + 32]
    d_slice = dep[foff:foff + 32]
    in_rodata = ro_off <= foff and foff + 32 <= ro_off + ro_size
    print(f"[slot] file [0x{foff:04x}, 0x{foff+32:04x}) (.rodata+0x{ro_rel:02x}) {label} in_rodata={in_rodata}")
    print(f"       canonical: {c_slice.hex()}")
    print(f"       deployed : {d_slice.hex()}")
    if c_slice != canon_val:
        errors.append(f"{label}: canonical bytes mismatch expected placeholder")
    if d_slice != dep_val:
        errors.append(f"{label}: deployed bytes mismatch expected program ID")

unexpected = [i for i in diff_indices if i not in expected_byte_map]
if unexpected:
    uranges = []
    for i in unexpected:
        if not uranges or i > uranges[-1][1] + 1:
            uranges.append([i, i])
        else:
            uranges[-1][1] = i
    for s, e in uranges:
        errors.append(f"UNEXPECTED differing range [0x{s:x}, 0x{e+1:x}) ({e - s + 1} bytes)")

text_diffs = [i for i in diff_indices if tx_off <= i < tx_off + tx_size]
if text_diffs:
    errors.append(f"UNEXPECTED differing bytes inside .text: {len(text_diffs)}")

if errors:
    for err in errors:
        print(f"FAIL: {err}", file=sys.stderr)
    raise SystemExit(1)

print("[diff] PASS: differing bytes are exclusively the four 32-byte .rodata program-ID slots; 0 .text bytes differ.")
PY

# 6. Optionally rebuild incrementally with the target IDs and require bit-for-bit equality.
if [[ "$VERIFY_ID_BOUND" -eq 1 ]]; then
    mkdir -p "$WORK_DIR/sbf-out-idbound"
    export ASPIS_R1_POOL_PROGRAM_ID="$POOL_ID"
    export ASPIS_R1_REGISTRY_PROGRAM_ID="$REGISTRY_ID"
    (
        cd "$WORK_DIR/tree/source"
        run_capped idbound \
            cargo-build-sbf \
                --manifest-path programs/r1-cost-probe/Cargo.toml \
                --sbf-out-dir "$WORK_DIR/sbf-out-idbound" \
                --tools-version "$TOOLS_VERSION" --arch v3 --offline \
                --features aspis -- --locked -j "$JOBS"
    )
    IDB_SO="$WORK_DIR/sbf-out-idbound/aspis_r1_cost_probe_program.so"
    IDB_SHA=$(sha256sum "$IDB_SO" | awk '{print $1}')
    DEP_SHA=$(sha256sum "$WORK_DIR/deployed.so" | awk '{print $1}')
    echo "[idbound] sha256=$IDB_SHA"
    if [[ "$IDB_SHA" != "$DEP_SHA" ]]; then
        echo "ERROR: ID-bound rebuild ($IDB_SHA) != deployed ELF ($DEP_SHA)" >&2
        exit 1
    fi
    echo "[idbound] PASS: incremental ID-bound rebuild matches deployed ELF bit for bit."
fi
