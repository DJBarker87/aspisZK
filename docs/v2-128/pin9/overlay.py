"""Apply the V2-PIN-5R4 client hardening overlay on top of V2-PIN-5R3."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
pin8 = here.parent / 'pin8'
root = Path(sys.argv[1]).resolve()
if root == here.parents[2]:
    sys.exit("Supply a separate PIN-5R2 build tree")
bench = sys.argv[2:] == ['--bench']
if sys.argv[2:] and not bench:
    sys.exit("Usage: overlay.py COPY [--bench]")

def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)

def write(path, content):
    if path.is_symlink() or root not in path.resolve().parents:
        raise ValueError(path)
    path.write_text(content)

# Start from the verified V2-PIN-5R3 overlay (which validates pin7-sources.sha256).
subprocess.run([sys.executable, '-B', str(pin8 / 'overlay.py'), str(root)] + (['--bench'] if bench else []), check=True)

wallet = root / 'v2-browser-wallet'

# 1. Builder canonicality in local_payment_v2.rs (shared by CLI and browser WASM).
lp = (wallet / 'src/local_payment_v2.rs').read_text()
lp = replace(lp, 'use aspis_core::field::M31;', 'use aspis_core::field::{M31, P};')
lp = replace(
    lp,
    '''    let value = n["value"].as_u64().ok_or("value")? as u32;
    let asset_id = n
        .get("asset")
        .and_then(Value::as_u64)
        .map(|x| x as u32)
        .unwrap_or(default_asset_id);''',
    '''    let value = parse_u32_value(&n["value"], "value")?;
    let asset_id = match n.get("asset") {
        Some(a) => parse_u32_field(a, "asset")?,
        None => {
            if default_asset_id >= P {
                return Err(format!("non-canonical default asset_id: {default_asset_id}"));
            }
            default_asset_id
        }
    };''',
)
lp = replace(
    lp,
    '        value: n["value"].as_u64().ok_or("value")? as u32,',
    '        value: parse_u32_value(&n["value"], "output.value")?,',
)
lp = replace(
    lp,
    '''    let asset_id = d
        .get("asset_id")
        .and_then(Value::as_u64)
        .map(|x| x as u32)
        .unwrap_or(if is_native { 1 } else { 77 });''',
    '''    let asset_id = match d.get("asset_id") {
        Some(a) => parse_u32_field(a, "deployment.asset_id")?,
        None => if is_native { 1 } else { 77 },
    };''',
)
lp = replace(
    lp,
    '    let in_val = input["value"].as_u64().ok_or("input.value")? as u32;',
    '    let in_val = parse_u32_value(&input["value"], "input.value")?;',
)
lp = replace(
    lp,
    '    let fee = v["fee"]["amount"].as_u64().ok_or("fee.amount")? as u32;',
    '    let fee = parse_u32_value(&v["fee"]["amount"], "fee.amount")?;',
)
lp = replace(
    lp,
    '        let (trace, stmt) = build_withdrawal_trace_24(',
    '        let (trace, stmt) = build_withdrawal_trace_24_canonical(',
)
lp = replace(
    lp,
    '        .map_err(|e| format!("build_withdrawal_trace_24: {e:?}"))?;',
    '        ?;',
)
lp = replace(
    lp,
    '        let (trace, stmt) = build_transfer_trace_24(',
    '        let (trace, stmt) = build_transfer_trace_24_canonical(',
)
lp = replace(
    lp,
    '        .map_err(|e| format!("build_transfer_trace_24: {e:?}"))?;',
    '        ?;',
)
lp = replace(
    lp,
    '\n#[cfg(test)]\nmod tests {',
    '\n' + (here / 'canonical_patch.rs').read_text() + '\n#[cfg(test)]\nmod tests {',
)
lp = replace(
    lp,
    '        assert_eq!(root, expected);\n    }\n}',
    '        assert_eq!(root, expected);\n    }\n\n' + (here / 'canonical_tests.rs').read_text() + '}',
)
write(wallet / 'src/local_payment_v2.rs', lp)

# 2. Browser WASM input validation in browser_flow_v2.rs.
bf = (wallet / 'src/browser_flow_v2.rs').read_text()
bf = replace(
    bf,
    'use crate::local_payment_v2::{\n    deployment24, dg24, hex, p, read_all_8_lanes_24, unhex, unhex_fixed,\n};',
    'use crate::local_payment_v2::{\n    deployment24, dg24, hex, p, read_all_8_lanes_24, unhex, unhex_fixed,\n    validate_browser_note_args, validate_deposit_amount_u64,\n};',
)
bf = replace(
    bf,
    '''    if u64::from(pay) + u64::from(fee) > u64::from(value) {
        return Err(js("payment and fee exceed note value"));
    }''',
    '    validate_browser_note_args(value, pay, fee, asset_id).map_err(js)?;',
)
bf = replace(
    bf,
    '''    let self_nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(self_key_hex).map_err(js)?;
    let self_nk = decode_digest24_canonical(&self_nk_bytes).map_err(js)?;
    let input_salt_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(input_salt_hex).map_err(js)?;
    let input_salt = decode_digest24_canonical(&input_salt_bytes).map_err(js)?;
    let change =
        construct_withdrawal_change_24(&self_nk, &input_salt, &self_nk, value, asset_id)''',
    '''    validate_browser_note_args(value, 0, 0, asset_id).map_err(js)?;
    let self_nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(self_key_hex).map_err(js)?;
    let self_nk = decode_digest24_canonical(&self_nk_bytes).map_err(js)?;
    let input_salt_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(input_salt_hex).map_err(js)?;
    let input_salt = decode_digest24_canonical(&input_salt_bytes).map_err(js)?;
    let change =
        construct_withdrawal_change_24(&self_nk, &input_salt, &self_nk, value, asset_id)''',
)
bf = replace(
    bf,
    '''    let amount = v["input"]["value"]
        .as_u64()
        .or_else(|| v.get("amount").and_then(Value::as_u64))
        .ok_or_else(|| js("deposit amount required"))? as u32;
    if amount == 0 || amount >= (1u32 << 30) {
        return Err(js("invalid deposit amount"));
    }''',
    '''    let raw_amount = v["input"]["value"]
        .as_u64()
        .or_else(|| v.get("amount").and_then(Value::as_u64))
        .ok_or_else(|| js("deposit amount required"))?;
    let amount = validate_deposit_amount_u64(raw_amount).map_err(js)?;''',
)
write(wallet / 'src/browser_flow_v2.rs', bf)

if bench:
    source_lib = (here.parent / 'wallet/src/lib.rs').read_text()
    write(wallet / 'src/lib.rs', source_lib + (here / 'fixture.rs').read_text())

# 3. Receipt minimisation in web/flow-worker.js: omit attempt index and durations
# from anything sent off-device (flow-receipt POST); retain them in postMessage/ui locally.
fw = (wallet / 'web/flow-worker.js').read_text()
fw = replace(
    fw,
    '''   // Defect D3: strictly minimal, secret-free, non-identifying receipt payload (no change_salt,
   // no spending keys, no connected/refund_destination, no OPFS journal, no request/verify_sig/nullifier).
   const receiptOutcome={
    ok:!publicOutcome.error,
    error:publicOutcome.error||null,
    proof_seconds:publicOutcome.proof_seconds??null,
    proof_bytes:publicOutcome.proof_bytes??null,
    attempt:publicOutcome.attempt??null,
    verify_cu:publicOutcome.verify_cu??null,
    compute_units:publicOutcome.compute_units??null,
    provider_signatures:publicOutcome.provider_signatures,
    transactions_sent:publicOutcome.transactions_sent,
    ledger:publicOutcome.ledger,
    scanned:data.step==='scan'?!!publicOutcome.scanned:undefined,
    step_seconds,
   };''',
    '''   // V2-PIN-5R4 receipt minimisation: omit secrets, linking identifiers, attempt index,
   // and all proving/step durations from anything sent off-device (keep them in local UI/logs only).
   const receiptOutcome={
    ok:!publicOutcome.error,
    error:publicOutcome.error||null,
    proof_bytes:publicOutcome.proof_bytes??null,
    verify_cu:publicOutcome.verify_cu??null,
    compute_units:publicOutcome.compute_units??null,
    provider_signatures:publicOutcome.provider_signatures,
    transactions_sent:publicOutcome.transactions_sent,
    ledger:publicOutcome.ledger,
    scanned:data.step==='scan'?!!publicOutcome.scanned:undefined,
   };''',
)
write(wallet / 'web/flow-worker.js', fw)

# Strengthen E2E D3 receipt audit to recursively reject attempt and all durations.
e2e = (wallet / 'v2_wallet_e2e.py').read_text()
e2e = replace(
    e2e,
    '    forbidden_keys = {"change_salt", "salt", "nullifier_key", "xwing_seed", "change_key", "refund_destination", "session", "verify_sig", "nullifier", "request"}',
    '    forbidden_keys = {"change_salt", "salt", "nullifier_key", "xwing_seed", "change_key", "refund_destination", "session", "verify_sig", "nullifier", "request", "attempt", "proof_seconds", "step_seconds", "phase_ms", "c1_ms", "c2_ms", "folded_ms"}',
)
e2e = replace(
    e2e,
    '''        out_obj = parsed.get("outcome", {})
        if isinstance(out_obj, dict):
            leaked = forbidden_keys.intersection(out_obj.keys())
            assert not leaked, f"D3 receipt leak in {rf.name}: {leaked}"
            assert parsed.get("journal", "") == "", f"D3 journal leaked in {rf.name}"''',
    '''        def check_keys(obj, path="root"):
            if isinstance(obj, dict):
                leaked = forbidden_keys.intersection(obj.keys())
                assert not leaked, f"D3/R4 receipt leak in {rf.name} at {path}: {leaked}"
                for k, val in obj.items():
                    check_keys(val, f"{path}.{k}")
            elif isinstance(obj, list):
                for idx, val in enumerate(obj):
                    check_keys(val, f"{path}[{idx}]")
        check_keys(parsed)
        assert parsed.get("journal", "") == "", f"D3 journal leaked in {rf.name}"''',
)
write(wallet / 'v2_wallet_e2e.py', e2e)
