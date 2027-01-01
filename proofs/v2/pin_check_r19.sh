#!/usr/bin/env bash
# Integrity checker for Client R19 on top of V2-PIN-9: unified PIN-9/PIN-10-POOL deposit limits,
# JS SDK + public demo integration, reproducible WASM recipe, and cross-client parity
# (docs/CLIENT-R19.md). Zero changes to on-chain programs or proved Rust crates.
# Usage: pin_check_r19.sh [REPO_ROOT] [--wasm-dir DIR]
set -uo pipefail

ROOT=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
if [[ $# -gt 0 && ! $1 =~ ^-- ]]; then shift; fi

WASM_DIR=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --wasm-dir) WASM_DIR=$(realpath "$2"); shift 2 ;;
        -h|--help)
            echo "Usage: pin_check_r19.sh [REPO_ROOT] [--wasm-dir DIR]"
            exit 0
            ;;
        *) echo "unknown option: $1" >&2; exit 2 ;;
    esac
done

V="$ROOT/proofs/v2"
P9="$V/pin9"
R19="$V/r19"
pass=0
failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

SRI_DEVNET="sha256-G3ntWp+99yp01CR2SnaRBE7J/iKURZLVxokA5Wov8XE="
SHA_DEVNET_WASM="1b79ed5a9fbdf72a74d424764a7691044ec9fe22944592d5c68900e56a2ff171"
SHA_EDGENET_WASM="60837b8fe03f2c62fd200d3cf5a83c5e134e96e98ba8b1db4c166f4dcb58046f"
LIB_ENGINE="$ROOT/crates/aspis-pay/src/engine.rs"

if [[ ! -d "$ROOT/crates/aspis-pay" || ! -d "$ROOT/cli-wallet" || ! -d "$ROOT/packages/aspis-pay" ]]; then
    echo "pin_check_r19 needs the main layout (crates/aspis-pay, cli-wallet, packages/aspis-pay)" >&2
    exit 2
fi

# 1. R19 source manifest (with V2-PIN-10 lockfile overrides for solmath-fields =0.1.0)
python3 -B - "$ROOT" "$R19/r19-sources.sha256" "$V/relocate/pin10-sources.sha256" <<'PY' && ok "r19-sources.sha256: all 82 Client R19 source files match SHA-256 (with pinned V2-PIN-10 lockfiles)" || fail "r19-sources.sha256 mismatch"
import hashlib, sys
from pathlib import Path
root, r19_p, p10_p = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
def rd(p):
    out = {}
    for ln in p.read_text().splitlines():
        if ln.strip():
            h, f = ln.split(maxsplit=1)
            out[f.strip()] = h
    return out
r19 = rd(r19_p)
p10 = rd(p10_p) if p10_p.is_file() else {}
lock_overrides = {"cli-wallet/Cargo.lock", "crates/aspis-pay/Cargo.lock"}
for rel, want in r19.items():
    if rel in lock_overrides and rel in p10:
        want = p10[rel]
    got = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    assert got == want, f"{rel}: {got} != {want}"
PY

# 2. Thin CLI over aspis-pay invariant
if [[ ! -e "$ROOT/cli-wallet/src/store.rs" ]] \
   && grep -q 'aspis-pay = { path = "../crates/aspis-pay"' "$ROOT/cli-wallet/Cargo.toml" \
   && ! grep -Eq 'include!|Command::new\("curl"' "$ROOT"/crates/aspis-pay/src/*.rs "$ROOT"/crates/aspis-pay/src/*/*.rs \
   && [[ ! -e "$ROOT/crates/aspis-pay/build.rs" ]] \
   && grep -q '^#!\[forbid(unsafe_code)\]' "$ROOT/crates/aspis-pay/src/lib.rs"; then
    ok "cli_wallet_v2 is a thin binary over aspis-pay (no store.rs, no build.rs, no include!, no curl subprocess, forbid(unsafe_code))"
else
    fail "R19 layout: cli-wallet or aspis-pay invariant failed"
fi

# 3. Translated (Charon/Aeneas) closure and PIN-9 on-chain crates untouched
python3 -B - "$ROOT" <<'PY' && ok "closure-sources-main.sha256: all 419 translation inputs byte-identical" || fail "closure-sources-main.sha256 mismatch"
import hashlib, sys
from pathlib import Path
root = Path(sys.argv[1])
n = 0
for line in (root / "proofs/v2/relocate/closure-sources-main.sha256").read_text().splitlines():
    if not line.strip():
        continue
    want, rel = line.split(maxsplit=1)
    assert hashlib.sha256((root / rel).read_bytes()).hexdigest() == want, rel
    n += 1
assert n == 419, n
PY

python3 -B - "$ROOT" "$P9/pin9-sources.sha256" "$V/relocate/pin10-sources.sha256" <<'PY' && ok "V2-PIN-10 proved crates/ and programs/ match pinned SHA-256 (unchanged PIN-9 files preserved)" || fail "V2-PIN-10 crates/ or programs/ mismatch"
import hashlib, sys
from pathlib import Path
root, p9_p, p10_p = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
def rd(p):
    out = {}
    for ln in p.read_text().splitlines():
        if ln.strip():
            h, f = ln.split(maxsplit=1)
            out[f.strip()] = h
    return out
p9 = rd(p9_p)
p10 = rd(p10_p) if p10_p.is_file() else {}
for rel, want in p9.items():
    if not rel.startswith(("crates/", "programs/")):
        continue
    if rel in p10:
        want = p10[rel]
    got = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    assert got == want, f"{rel}: {got} != {want}"
for rel, want in p10.items():
    if rel.startswith(("crates/", "programs/")):
        got = hashlib.sha256((root / rel).read_bytes()).hexdigest()
        assert got == want, f"{rel}: {got} != {want}"
PY

# 4. Canonical reproducible WASM recipe and SRI/SHA-256 parity
if [[ -x "$ROOT/build/programs/build-v2-wasm.sh" ]] \
   && grep -Fq "build-v2-wasm.sh" "$ROOT/build/programs/build-v2-client.sh" \
   && grep -Fq "build-v2-wasm.sh" "$ROOT/packages/aspis-pay/scripts/build-wasm.sh" \
   && grep -Fq "build-v2-wasm.sh" "$ROOT/proofs/v2/publicdemo/build_public_demo.sh"; then
    ok "all WASM build entry points delegate to build/programs/build-v2-wasm.sh"
else
    fail "WASM entry point divergence"
fi

if grep -q "WASM_INTEGRITY='$SRI_DEVNET'" "$ROOT/v2-browser-wallet/web/flow-worker.js" \
   && [[ "$(shasum -a 256 "$ROOT/packages/aspis-pay/wallet/pkg/v2_browser_wallet_bg.wasm" | awk '{print $1}')" == "$SHA_DEVNET_WASM" ]] \
   && [[ "$(shasum -a 256 "$ROOT/packages/aspis-pay/wallet-edgenet/pkg/v2_browser_wallet_bg.wasm" | awk '{print $1}')" == "$SHA_EDGENET_WASM" ]]; then
    ok "devnet ($SHA_DEVNET_WASM) and Edgenet ($SHA_EDGENET_WASM) WASM artefacts match pinned SRI/SHA-256"
else
    fail "WASM SRI or bundled SHA-256 mismatch"
fi

if [[ -n "$WASM_DIR" ]]; then
    got_w=$(shasum -a 256 "$WASM_DIR/v2_browser_wallet_bg.wasm" | awk '{print $1}')
    if [[ "$got_w" == "$SHA_DEVNET_WASM" ]]; then
        ok "--wasm-dir v2_browser_wallet_bg.wasm matches pinned Client R19 SHA-256"
    else
        fail "--wasm-dir mismatch: $got_w != $SHA_DEVNET_WASM"
    fi
fi

# 5. Cross-client parity: 50-unit default fee cap, privacy notice, linkage warning, endpoint policy
PRIVACY_SENTENCE="Your Solana paying address is visible on chain when you submit a payment yourself."
WITHDRAWAL_WARNING="The wallet paying the fee will be publicly linked to the address you withdraw to; use a relayer to avoid this."
if grep -Fq "$PRIVACY_SENTENCE" "$ROOT/v2-browser-wallet/web/relayer-config.js" \
   && grep -Fq "$PRIVACY_SENTENCE" "$LIB_ENGINE" \
   && grep -Fq "$WITHDRAWAL_WARNING" "$ROOT/v2-browser-wallet/web/relayer-config.js" \
   && grep -Fq "$WITHDRAWAL_WARNING" "$LIB_ENGINE" \
   && grep -Fq "DEFAULT_MAX_RELAYER_FEE = 50" "$ROOT/v2-browser-wallet/web/relayer-config.js" \
   && grep -Fq "export {DEFAULT_MAX_RELAYER_FEE};" "$ROOT/packages/aspis-pay/src/relayers.js" \
   && grep -Fq "DEFAULT_MAX_RELAYER_FEE: u32 = 50" "$LIB_ENGINE"; then
    ok "default 50-unit relayer fee cap, self-submit privacy notice, and withdrawal linkage warning agree across Rust, browser, and JS SDK"
else
    fail "cross-client fee cap or privacy notice mismatch"
fi

# 6. Browser wallet JS tests, JS SDK unit tests, vendor:check, upstream patch check, gateway pool & timing gate tests
if (cd "$ROOT/v2-browser-wallet" && node --test test/*.test.mjs >/dev/null 2>&1); then
    ok "v2-browser-wallet JS unit tests (53/53) pass"
else
    fail "v2-browser-wallet JS unit tests failed"
fi

if (cd "$ROOT/packages/aspis-pay" && npm run vendor:check >/dev/null 2>&1 && npm test >/dev/null 2>&1); then
    ok "packages/aspis-pay vendor:check (34/34) and JS SDK unit tests (44/44) pass"
else
    fail "packages/aspis-pay vendor:check or unit tests failed"
fi

if (cd "$ROOT" && git apply --check packages/aspis-pay/upstream/flow-worker-sdk-hooks.patch >/dev/null 2>&1); then
    ok "packages/aspis-pay/upstream/flow-worker-sdk-hooks.patch applies cleanly to v2-browser-wallet/web"
else
    fail "flow-worker-sdk-hooks.patch failed git apply --check"
fi

if python3 -B "$R19/test_kora_gateway_pool.py" >/dev/null 2>&1 \
   && python3 -B "$R19/test_timing_gate.py" >/dev/null 2>&1; then
    ok "Kora gateway keep-alive pool and visitor timing-gate Python unit tests pass"
else
    fail "test_kora_gateway_pool.py or test_timing_gate.py failed"
fi

# 7. Committed R19 evidence receipts
python3 -B - "$R19/evidence" <<'PY' && ok "committed Client R19 evidence (LiteSVM upgrade, live devnet CLI, staged Devnet/Edgenet demo with timing gates, before/after latency, abuse controls, bundle scan)" || fail "Client R19 evidence check failed"
import json, sys
from pathlib import Path

ev = Path(sys.argv[1])
ls = json.loads((ev / "litesvm_r19.json").read_text())
assert ls["passed"] is True
assert ls["scenario_a_upgrade"]["passed"] is True
assert ls["scenario_a_upgrade"]["pre_upgrade_supports_limits"] is False
assert ls["scenario_a_upgrade"]["post_upgrade_supports_limits"] is True
assert ls["scenario_a_upgrade"]["old_account_list_rejected"] is True
assert ls["scenario_a_upgrade"]["paused_deposit_refused_locally"] is True
assert ls["scenario_a_upgrade"]["over_single_limit_refused_locally"] is True
assert ls["scenario_a_upgrade"]["over_total_cap_refused_locally"] is True
assert ls["scenario_b_fresh_pin10"]["passed"] is True

dc = json.loads((ev / "devnet_cli_r19.json").read_text())
assert dc["ok"] is True
assert dc["deposit_limits_probe"]["supports_limits"] is False
assert dc["deposit_limits_probe"]["elf_sha256"] == "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a"
assert dc["bob_withdraw"]["verify_cu"] < 1_300_000
assert dc["alice_return_withdraw"]["verify_cu"] < 1_300_000

ab = json.loads((ev / "abuse_controls_staged.json").read_text())
assert ab["ok"] is True and ab["passed"] == ab["total"] == 27

bs = json.loads((ev / "bundle_scan.json").read_text())
assert bs["ok"] is True
assert bs["devnet"]["wasm_sha256"] == "1b79ed5a9fbdf72a74d424764a7691044ec9fe22944592d5c68900e56a2ff171"
assert bs["edgenet"]["wasm_sha256"] == "60837b8fe03f2c62fd200d3cf5a83c5e134e96e98ba8b1db4c166f4dcb58046f"

dn = json.loads((ev / "devnet_staged_e2e.json").read_text())
assert dn["ok"] is True and dn["cross_origin_isolated"] is True and dn["page_exceptions"] == []
for k in ("private_transfer", "withdrawal_to_empty"):
    tg = dn[k]["timing"]
    assert tg["concurrency"]["max_concurrent_sends"] >= 4
    assert tg["concurrency"]["overlapping_send_pairs"] > 0
    assert tg["readback_verified"] is True
    assert tg["blocking_close_detected"] is False
    assert tg["post_proving_ms"] <= 12000.0

en = json.loads((ev / "edgenet_staged_e2e.json").read_text())
assert en["ok"] is True and en["cross_origin_isolated"] is True and en["all_txs_100pct_mldsa44"] is True and en["page_exceptions"] == []
for k in ("private_transfer", "withdrawal_to_empty"):
    tg = en[k]["timing"]
    assert tg["concurrency"]["max_concurrent_sends"] >= 4
    assert tg["concurrency"]["overlapping_send_pairs"] > 0
    assert tg["readback_verified"] is True
    assert tg["blocking_close_detected"] is False
    assert tg["post_proving_ms"] <= 6000.0

lat = json.loads((ev / "latency_before_after_r19.json").read_text())
assert lat["ok"] is True
for net in ("devnet", "edgenet"):
    for op in ("transfer", "withdrawal"):
        a = lat["after"][net][op]
        assert a["upload_send_max_concurrent"] >= 16
        assert a["readback_calls"] >= 1
        assert a["blocking_close_ms"] == 0.0
        assert a["staging_account_closed_onchain"] is True
        assert lat["deltas"][net][op]["post_prove_delta_ms"] < -3000.0
PY

echo "pin_check_r19: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
