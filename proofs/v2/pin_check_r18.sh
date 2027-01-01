#!/usr/bin/env bash
# Integrity checker for Client R18 on top of V2-PIN-9: the wallet logic of cli_wallet_v2 moved
# into the aspis-pay library (docs/ASPIS-PAY-R18.md); no on-chain or translated source changed.
# Usage: pin_check_r18.sh [REPO_ROOT] [--bin-dir DIR] [--wasm-dir DIR]
set -uo pipefail

ROOT=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
if [[ $# -gt 0 && ! $1 =~ ^-- ]]; then shift; fi

BIN_DIR=""
WASM_DIR=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --bin-dir) BIN_DIR=$(realpath "$2"); shift 2 ;;
        --wasm-dir) WASM_DIR=$(realpath "$2"); shift 2 ;;
        -h|--help)
            echo "Usage: pin_check_r18.sh [REPO_ROOT] [--bin-dir DIR] [--wasm-dir DIR]"
            exit 0
            ;;
        *) echo "unknown option: $1" >&2; exit 2 ;;
    esac
done

V="$ROOT/proofs/v2"
P9="$V/pin9"
R17="$V/r17"
R18="$V/r18"
pass=0
failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

SRI_R17="sha256-9eIE1w1dlO6ax51sg5KsnSsSHYaeYK4ze9q3NeR0fy0="
CHECK_TREE="$ROOT"
CLI_MAIN="$ROOT/crates/aspis-pay/src/engine.rs"
LIB_ENGINE="$ROOT/crates/aspis-pay/src/engine.rs"

if [[ ! -d "$ROOT/crates/aspis-pay" || ! -d "$ROOT/cli-wallet" ]]; then
    echo "pin_check_r18 needs the main layout (crates/aspis-pay and cli-wallet)" >&2
    exit 2
fi

if (cd "$ROOT" && shasum -a 256 -c "$R18/r18-sources.sha256" >/dev/null 2>&1); then
    ok "r18-sources.sha256: all $(grep -c . "$R18/r18-sources.sha256") Client R18 source files match SHA-256"
else
    fail "r18-sources.sha256 mismatch"
fi

if [[ ! -e "$ROOT/cli-wallet/src/store.rs" ]] \
   && grep -q 'aspis-pay = { path = "../crates/aspis-pay"' "$ROOT/cli-wallet/Cargo.toml" \
   && ! grep -Eq 'include!|Command::new\("curl"' "$ROOT"/crates/aspis-pay/src/*.rs "$ROOT"/crates/aspis-pay/src/*/*.rs \
   && [[ ! -e "$ROOT/crates/aspis-pay/build.rs" ]] \
   && grep -q '^#!\[forbid(unsafe_code)\]' "$ROOT/crates/aspis-pay/src/lib.rs"; then
    ok "cli_wallet_v2 is a thin binary over aspis-pay (no store.rs, no build.rs, no include!, no curl subprocess, forbid(unsafe_code))"
else
    fail "R18 layout: cli-wallet still carries wallet logic or aspis-pay patches/includes sources"
fi

# Translated (Charon/Aeneas) inputs: the frozen closure list must match byte for byte.
python3 -B - "$ROOT" <<'PY' && ok "closure-sources-main.sha256: every listed translation input byte-identical" || fail "closure-sources-main.sha256 mismatch"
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
assert n > 0
PY

# Every R17 source file outside the CLI is unchanged in R18.
grep -v ' docs/v2-128/cli-wallet/' "$R17/r17-sources.sha256" >"$T/r17-noncli.sha256"
if (cd "$ROOT" && shasum -a 256 -c "$T/r17-noncli.sha256" >/dev/null 2>&1); then
    ok "the 15 non-CLI Client R17 source files (browser wallet, relayer, service) are unchanged"
else
    fail "a non-CLI Client R17 source file changed"
fi

# Verify every on-chain and core crate file from PIN-9 is untouched by R17.
grep -E '  (crates/|programs/)' "$P9/pin9-sources.sha256" >"$T/pin9-onchain.sha256"
if (cd "$CHECK_TREE" && shasum -a 256 -c "$T/pin9-onchain.sha256" >/dev/null 2>&1); then
    ok "V2-PIN-9 crates/ and programs/ are byte-identical (zero on-chain change)"
else
    fail "V2-PIN-9 crates/ or programs/ modified"
fi

if grep -q "WASM_INTEGRITY='$SRI_R17'" "$CHECK_TREE/v2-browser-wallet/web/flow-worker.js"; then
    ok "flow-worker.js embeds pinned Client R17 WASM_INTEGRITY SRI"
else
    fail "flow-worker.js WASM_INTEGRITY mismatch"
fi

PRIVACY_SENTENCE="Your Solana paying address is visible on chain when you submit a payment yourself."
WITHDRAWAL_WARNING="The wallet paying the fee will be publicly linked to the address you withdraw to; use a relayer to avoid this."
if grep -Fq "$PRIVACY_SENTENCE" "$CHECK_TREE/v2-browser-wallet/web/relayer-config.js" \
   && grep -Fq "$PRIVACY_SENTENCE" "$LIB_ENGINE" \
   && grep -Fq "$WITHDRAWAL_WARNING" "$CHECK_TREE/v2-browser-wallet/web/relayer-config.js" \
   && grep -Fq "$WITHDRAWAL_WARNING" "$LIB_ENGINE"; then
    ok "explicit self-submit privacy notice and withdrawal linkage warning present in browser and aspis-pay (CLI) sources"
else
    fail "privacy notice or withdrawal linkage warning missing"
fi

# Verify built-in relayer endpoint policy:
# - Devnet/Edgenet client defaults may reference the public Kora demo gateways (aspis.djbmaths.uk/relay/{devnet,edgenet}).
# - Mainnet default relayer list MUST be empty ([]) in both browser and CLI.
# - relayer_v2, demo_server_v2, kora gateway/sweeper, and all config templates MUST contain zero owner hosts.
python3 -B - "$CHECK_TREE" "$LIB_ENGINE" "$R17" <<'PY' && ok "mainnet default relayers empty; zero owner hosts in relayer, gateway, sweeper, and templates" || fail "endpoint policy check failed"
import re, sys
from pathlib import Path

t, cli_main, r17 = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
url_re = re.compile(r"https?://([^\s'\"`<>)/:,\\]+)")
allowed_hosts = {
    "localhost", "127.0.0.1", "[::1]",
    "explorer.solana.com", "api.devnet.solana.com", "api.mainnet-beta.solana.com",
    "edgenet.solana.com", "example.com", "example.org",
}
def host_allowed(h: str, allow_demo: bool = False) -> bool:
    h = h.lower()
    if h.startswith("{") or h in allowed_hosts:
        return True
    if allow_demo and h == "aspis.djbmaths.uk":
        return True
    return h.endswith((".example", ".example.org", ".example.com", ".local"))

# Mainnet built-in lists must be empty in both browser and CLI
rc_txt = (t / "v2-browser-wallet/web/relayer-config.js").read_text()
cli_txt = cli_main.read_text()
assert "mainnet: Object.freeze([])" in rc_txt, "browser mainnet default relayers must be empty"
assert "BUILTIN_MAINNET_RELAYERS: &[&str] = &[];" in cli_txt, "aspis-pay mainnet default relayers must be empty"
assert "_ => Vec::new()," in (t / "crates/aspis-pay/src/cluster.rs").read_text(), "aspis-pay cluster defaults: mainnet empty"

demo_allowed_targets = [
    t / "v2-browser-wallet/web/relayer-config.js",
    cli_main,
    t / "crates/aspis-pay/src/cluster.rs",
    t / "crates/aspis-pay/src/lib.rs",
    t / "crates/aspis-pay/src/wallet.rs",
    t / "cli-wallet/src/main.rs",
]
strict_targets = [
    t / "v2-browser-wallet/demo_server_v2.py",
    t / "v2-wallet-service/src/bin/relayer_v2.rs",
    r17 / "relayer.example.json",
    r17 / "kora.example.toml",
    r17 / "signers.example.toml",
    r17 / "kora-gateway.example.json",
    r17 / "run_relayer.sh",
    r17 / "run_kora_gateway.sh",
    r17 / "kora_aspis_gateway.py",
    r17 / "kora_orphan_sweeper.py",
    r17 / "kora_mldsa44_signer.rs",
]
bad = []
for p in demo_allowed_targets:
    for m in url_re.finditer(p.read_text()):
        if not host_allowed(m.group(1), allow_demo=True):
            bad.append(f"{p.name}: {m.group(0)}")
for p in strict_targets:
    for m in url_re.finditer(p.read_text()):
        if not host_allowed(m.group(1), allow_demo=False):
            bad.append(f"{p.name}: {m.group(0)}")
assert not bad, f"disallowed URLs: {bad}"
PY


# R17 and R18 cli_wallet_v2 binaries through the same signed LiteSVM lifecycle with the PIN-9 ELFs.
python3 -B - "$P9" "$R18/evidence" <<'PY' && ok "LiteSVM lifecycle: R17 and R18 cli_wallet_v2 pass with identical balances, restores and viewing-key results (PIN-9 ELFs)" || fail "R18 LiteSVM lifecycle"
import csv, json, sys
from pathlib import Path
p9, ev = Path(sys.argv[1]), Path(sys.argv[2])
elfs9 = {r["artifact"]: r["sha256"] for r in csv.DictReader((p9 / "receipts/pin9-elf.tsv").open(), delimiter="\t")}
a = json.loads((ev / "wallet-litesvm-r17.json").read_text())
b = json.loads((ev / "wallet-litesvm-r18.json").read_text())
for d in (a, b):
    assert d["passed"] is True
    for name, h in d["elfs"].items():
        assert elfs9[name] == h, name
    for k in ("transfer_bob_verify_cu", "transfer_issued_verify_cu", "withdrawal_bob_verify_cu"):
        assert 0 < d[k] < 1_300_000
same = ("alice_unspent", "alice_spent_notes", "fvk_unspent", "fvk_spent_notes", "fvk_spent_status", "ivk_spent_status",
        "ivk_spent_notes", "bob_unspent", "phrase_restore_match", "solflare_password_restore_match",
        "transfer_bob_overlapped_prepare", "transfer_bob_local_update", "withdrawal_bob_overlapped_prepare")
for k in same:
    assert a[k] == b[k], k
assert b["alice_unspent"] == 226 and b["bob_unspent"] == 23
PY

# R18 live devnet record from a project outside the repository.
python3 -B - "$ROOT/crates/aspis-pay/evidence/devnet-r18-20261231.json" <<'PY' && ok "R18 devnet record: deposit, private pay past uncheckpointed notes, withdrawal to a new empty address, restored history" || fail "R18 devnet record"
import json, sys
d = json.load(open(sys.argv[1]))
assert d["genesis"] == "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
assert "http" not in json.dumps(d["runs"]).replace("https://aspis.djbmaths.uk/relay/devnet", "")
for run in d["runs"]:
    assert run["deposit"]["compute_units"] > 0
    for k in ("pay", "withdraw"):
        for r in run[k]["receipts"]:
            assert 0 < r["verify_compute_units"] < 1_300_000 and len(r["verify_signature"]) > 60
    w = run["withdraw"]
    assert w["destination_lamports_before"] == 0 and w["destination_lamports_after"] == 12_000_000
    assert len(run["restored_history"]["outgoing"]) >= 1
assert any(r["pay"].get("proceeded_with_newer_uncheckpointed_notes") for r in d["runs"])
PY
# Run the 9 current browser Node.js unit test suites when Node >= 20 is installed
# (keys-flow-v2.test.mjs is the pre-R16 single-key regex test left unchanged by R16/PIN-9).
if command -v node >/dev/null 2>&1; then
    NODE_MAJOR=$(node -p "process.versions.node.split('.')[0]")
    if [[ "$NODE_MAJOR" -ge 20 ]]; then
        if (cd "$CHECK_TREE/v2-browser-wallet" && node --test \
                test/deposit-reconcile-v2.test.mjs \
                test/dest-facts-v2.test.mjs \
                test/dupnf-check-v2.test.mjs \
                test/expiry-v2.test.mjs \
                test/ordinary-v2.test.mjs \
                test/poll-status-v2.test.mjs \
                test/relayer-config.test.mjs \
                test/split-v2.test.mjs \
                test/wasm-sri-v2.test.mjs >/dev/null 2>&1); then
            ok "browser JS unit suites (9 suites, 42 tests) passed"
        else
            fail "browser JS unit suites failed"
        fi
    else
        echo "SKIP browser JS unit suites (requires Node >= 20, found v$(node -v))"
    fi
fi

# Cross-check committed R17 receipts against V2-PIN-9 ELFs and SRI.
python3 -B - "$P9" "$R17" "$SRI_R17" <<'PY' && ok "committed R17 receipts (historical, client R17): native bins, WASM SRI, LiteSVM, devnet CLI/relayer/Kora/sweeper, devnet & Edgenet public HTTPS browser" || fail "R17 receipt verification"
import csv, json, sys
from pathlib import Path

p9 = Path(sys.argv[1])
r17 = Path(sys.argv[2])
sri_r17 = sys.argv[3]
ev = r17 / "evidence"

with (p9 / "receipts/pin9-elf.tsv").open() as f:
    elfs9 = {row["artifact"]: row["sha256"] for row in csv.DictReader(f, delimiter="\t")}

# Native binaries
nb = list(csv.DictReader((ev / "native-bins-r17.tsv").open(), delimiter="\t"))
assert {row["artifact"] for row in nb} == {"cli_wallet_v2", "relayer_v2", "setup_v2", "keeper_v2", "cosigner_v2"}
for row in nb:
    assert int(row["bytes"]) > 0 and len(row["sha256"]) == 64

# Production WASM
w_name, w_bytes, w_sha, w_sri = (ev / "wasm-prod-r17.tsv").read_text().strip().split("\t")
assert w_name == "v2_browser_wallet_bg.wasm"
assert int(w_bytes) == 2451013
assert len(w_sha) == 64
assert w_sri == sri_r17

# LiteSVM R17 regression against V2-PIN-9 ELFs
ls = json.loads((ev / "wallet17-litesvm.json").read_text())
assert ls["passed"] is True
for name in ("aspis_pool.so", "aspis_r1_cost_probe_program.so", "aspis_registry.so", "aspis_upload.so"):
    assert ls["elfs"][name] == elfs9[name], f"LiteSVM ELF mismatch for {name}"
assert ls["transfer_bob_verify_cu"] < 1_300_000
assert ls["transfer_issued_verify_cu"] < 1_300_000
assert ls["withdrawal_bob_verify_cu"] < 1_300_000
assert ls["fvk_unspent"] == ls["alice_unspent"] == 226
assert ls["fvk_spent_notes"] == 2

# Devnet CLI, relayer, Kora, and sweeper receipts
dc = json.loads((ev / "devnet_cli_r17.json").read_text())
assert dc["genesis"] == "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
for key in (
    "cli_self_submit",
    "cli_relayer_fallback_self_submit",
    "independent_relayer",
    "kora_parallel_free",
    "kora_paid_native_sol",
):
    tx = dc[key]["verify_tx"]
    assert tx["err"] is None, f"{key} verify tx failed"
    assert tx["version"] == 1
    assert 0 < tx["cu"] < 1_300_000, f"{key} CU out of bounds: {tx['cu']}"
assert dc["cli_relayer_fallback_self_submit"]["fallback_to_self_submit"] is True
assert dc["independent_relayer"]["cors_preflight_204"] is True
assert dc["independent_relayer"]["registry_v1_autodetected"] is True
assert dc["independent_relayer"]["payout_delta_lamports"] == 19_000_000
assert dc["kora_parallel_free"]["kora_sign_only_uploads"] is True
assert dc["kora_paid_native_sol"]["negative_rejected_code"] == -32001
assert dc["kora_paid_native_sol"]["kora_payout_delta_lamports"] == 15_000_000
sw = dc["kora_orphan_sweeper"]
assert len(sw["accounts_closed"]) == 2
assert sw["net_recovered_lamports"] == sw["locked_rent_lamports"] - 5000 == 175_723_300

# Devnet Browser R17 receipt
db = json.loads((ev / "devnet_browser_r17.json").read_text())
assert db["genesis"] == "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
assert db["config_relayers"] == []
assert db["relay_fees_http_status"] == 404
br = db["browser_r17"]
assert br["default_submission_state"]["mode"] == "self"
assert br["fallback_submission_state"]["fallback"] is True
assert br["send_privacy_notice"]["hidden"] is False
assert br["page_exceptions"] == 0
assert br["provider_signatures"] == 1
assert br["verify_tx"]["err"] is None
assert br["verify_tx"]["version"] == 1
assert 0 < br["verify_tx"]["cu"] < 1_300_000
assert br["recipient_acct2_balance"][0]["value"] == "50"

# Round 2 public-HTTPS receipts: Devnet CLI Automatic, Devnet Browser Public, Edgenet ML-DSA-44 Browser Public
dca = json.loads((ev / "devnet_cli_auto_r17.json").read_text())
assert dca["genesis"] == "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
assert dca["default_relayers"]["relayers"] == ["https://aspis.djbmaths.uk/relay/devnet"]
assert dca["public_relay_fees"]["payout_account"] != dca["public_relay_fees"]["kora_signer"]
for key in (
    "auto_transfer_public_kora",
    "auto_withdrawal_public_kora",
    "cheapest_relayer_selection",
    "relayer_down_transfer_fallback",
    "destination_pays_withdrawal",
):
    tx = dca[key]["verify_tx"]
    assert tx["err"] is None and tx["version"] == 1 and 0 < tx["cu"] < 1_300_000, f"{key}: {tx}"
assert dca["auto_transfer_public_kora"]["kora_payout_delta"] == 10_000_000
assert dca["auto_withdrawal_public_kora"]["dest_before_lamports"] == 0
assert dca["auto_withdrawal_public_kora"]["dest_after_lamports"] == 30_000_000
assert dca["cheapest_relayer_selection"]["relayer_used"] == "https://aspis.djbmaths.uk/relay/devnet"
assert dca["relayer_down_transfer_fallback"]["fallback_to_self_submit"] is True
assert dca["relayer_down_withdrawal_refused"]["exit_code"] != 0
assert dca["withdrawal_linkage_guard_refused"]["exit_code"] != 0
assert dca["destination_pays_withdrawal"]["depositor_absent_from_signers"] is True
assert dca["destination_pays_withdrawal"]["linkage_warning"] is False
assert dca["destination_pays_withdrawal"]["dest_net_delta_lamports"] == 24_426_800
assert dca["recipient_b_balance"][0]["value"] == "80"

bdp = json.loads((ev / "browser_devnet_public_r17.json").read_text())
assert bdp["genesis"] == "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
assert bdp["automatic_initial_state"]["mode"] == "auto"
assert bdp["automatic_initial_state"]["relayer"] == "https://aspis.djbmaths.uk/relay/devnet"
assert bdp["automatic_initial_state"]["relayer_protocol"] == "kora"
for key in (
    "auto_transfer_public_kora",
    "auto_withdrawal_public_kora",
    "relayer_down_transfer_fallback",
    "relayer_down_withdrawal_dest_pays",
):
    tx = bdp[key]["verify_tx"]
    assert tx["err"] is None and tx["version"] == 1 and 0 < tx["cu"] < 1_300_000, f"bdp {key}: {tx}"
assert bdp["auto_withdrawal_public_kora"]["dest_after_lamports"] == 30_000_000
assert bdp["relayer_down_withdrawal_dest_pays"]["depositor_absent"] is True
assert bdp["relayer_down_withdrawal_dest_pays"]["dest_net_delta_lamports"] == 19_426_800
assert bdp["page_exceptions"] == 0

bep = json.loads((ev / "browser_edgenet_public_r17.json").read_text())
assert bep["genesis"] == "AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC"
assert bep["automatic_initial_state"]["mode"] == "auto"
assert bep["automatic_initial_state"]["relayer"] == "https://aspis.djbmaths.uk/relay/edgenet"
assert bep["automatic_initial_state"]["relayer_protocol"] == "kora"
for key in ("auto_transfer_public_kora", "auto_withdrawal_public_kora", "relayer_down_transfer_fallback"):
    tx = bep[key]["verify_tx"]
    assert tx["err"] is None and tx["version"] == 2 and tx["all_mldsa44"] is True and tx["ed25519_signers"] == 0 and 0 < tx["cu"] < 1_300_000, f"bep {key}: {tx}"
assert bep["auto_withdrawal_public_kora"]["dest_after_lamports"] == 30_000_000
assert bep["relayer_down_withdrawal_dialog"]["dialog_dom"]["hidden"] is False
assert bep["relayer_down_withdrawal_dialog"]["dialog_dom"]["warningHidden"] is False
assert bep["page_exceptions"] == 0

# Run logs: zero swaps across every run; every build/test/final verification exited 0
rows = {r["step"]: r for r in csv.DictReader((ev / "runs-r17.tsv").open(), delimiter="\t")}
for r in rows.values():
    assert int(r["swaps"]) == 0, f"swaps > 0 in {r}"
for must_zero in (
    "kora_build", "wallet_unit", "relayer_unit", "cli_unit",
    "build_service", "build_cli", "build_wasm_prod", "bindgen_prod",
    "wasm_node", "wallet17_litesvm", "devnet_sweeper_r17", "devnet_browser_r17",
    "kora_build_r2", "kora_mldsa44_build", "wallet_unit2", "relayer_unit2", "cli_unit2",
    "build_service2", "build_cli2", "build_wasm_prod2", "bindgen_prod2",
    "build_wasm_pq", "bindgen_pq", "devnet_cli_auto",
    "browser_devnet_public", "browser_edgenet_public",
):
    assert int(rows[must_zero]["exit"]) == 0, f"non-zero exit for {must_zero}"
PY

if [[ -n "$BIN_DIR" ]]; then
    python3 -B - "$R17/evidence/native-bins-r17.tsv" "$BIN_DIR" <<'PY' && ok "BIN directory matches native-bins-r17.tsv (4 service binaries; cli_wallet_v2 changed in R18)" || fail "BIN directory mismatch"
import csv, hashlib, sys
from pathlib import Path
with Path(sys.argv[1]).open() as f:
    for row in csv.DictReader(f, delimiter="\t"):
        if row["artifact"] == "cli_wallet_v2":
            continue
        d = Path(sys.argv[2]) / row["artifact"]
        assert d.is_file() and d.stat().st_size == int(row["bytes"])
        assert hashlib.sha256(d.read_bytes()).hexdigest() == row["sha256"]
PY
fi

if [[ -n "$WASM_DIR" ]]; then
    python3 -B - "$R17/evidence/wasm-prod-r17.tsv" "$WASM_DIR" <<'PY' && ok "WASM directory matches wasm-prod-r17.tsv" || fail "WASM directory mismatch"
import hashlib, sys
from pathlib import Path
name, nbytes, want, _sri = Path(sys.argv[1]).read_text().strip().split("\t")
target = Path(sys.argv[2]) / name
assert target.is_file() and target.stat().st_size == int(nbytes)
assert hashlib.sha256(target.read_bytes()).hexdigest() == want
PY
fi

echo "pin_check_r18: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
