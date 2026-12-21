"""Instrument private copies of the signed PIN-5 lifecycle matrix and chain harness:
1. Assert the exact NullifierAlreadyConsumed error code (0x41532026 / Custom(1095966758))
   on every replay rejection (both native SOL and SPL).
2. Log verifier CPI call counts and before/after native SOL balances for SOL-withdrawal-fee37.
"""
from pathlib import Path
import sys

mode, out_path = sys.argv[1], Path(sys.argv[2])
base = Path(__file__).resolve().parents[1]

def replace_once(text, old, new, label):
    if text.count(old) != 1:
        sys.exit(f"Expected 1 occurrence for {label}, found {text.count(old)}")
    return text.replace(old, new, 1)

if mode == "lifecycle":
    text = (base / "pin5/v2_pin5_lifecycle_matrix.rs").read_text()
    text = replace_once(
        text,
        '    Ok((res.compute_units_consumed, tx_bytes, res.return_data.data))',
        '''    if let Some(ix) = ixs.iter().find(|ix| ix.data.starts_with(b"ASQ2")) {
        let calls = res.logs.iter().filter(|s| **s == format!("Program {} invoke [2]", VERIFIER)).count();
        let successes = res.logs.iter().filter(|s| **s == format!("Program {} success", VERIFIER)).count();
        ensure!(calls == 1 && successes == 1, "expected 1 verifier CPI, got {calls}/{successes}");
        println!("  [cpi] calls={calls} successes={successes} bytes={} cu={}", ix.data.len(), res.compute_units_consumed);
    }
    Ok((res.compute_units_consumed, tx_bytes, res.return_data.data))''',
        "lifecycle cpi log",
    )
    text = replace_once(
        text,
        '''        ensure!(
            replay_err.contains("InstructionError") && !replay_err.contains("AlreadyProcessed"),
            "{case_name}: replay did not hit program rejection: {replay_err}"
        );''',
        '''        let is_nullifier_consumed = replay_err.contains("Custom(1095966758)")
            || replay_err.contains("0x41532026")
            || replay_err.contains("1095966758");
        ensure!(
            replay_err.contains("InstructionError")
                && !replay_err.contains("AlreadyProcessed")
                && is_nullifier_consumed,
            "{case_name}: expected NullifierAlreadyConsumed (0x41532026 / Custom(1095966758)), got {replay_err}"
        );
        println!("  [replay] {case_name}: NullifierAlreadyConsumed (Custom(1095966758) / 0x41532026) confirmed");''',
        "lifecycle replay error code",
    )
    text = replace_once(
        text,
        '''        payment_cases.push(serde_json::json!({''',
        '''        println!(
            "  [deltas] {case_name}: vault={v_before}->{v_after} dest={d_before}->{d_after} fee={p_before}->{p_after} unit={unit}"
        );
        payment_cases.push(serde_json::json!({''',
        "lifecycle balance deltas log",
    )
    text = replace_once(
        text,
        '            "replay_unchanged": true',
        '''            "vault_before": v_before,
            "vault_after": v_after,
            "dest_before": d_before,
            "dest_after": d_after,
            "payout_before": p_before,
            "payout_after": p_after,
            "unit_scale": unit,
            "replay_error_code": "0x41532026 (Custom(1095966758) NullifierAlreadyConsumed)",
            "replay_unchanged": true''',
        "lifecycle json fields",
    )
    out_path.write_text(text)
elif mode == "chain":
    text = (base / "pin5/v2_pin5_chain_fixtures.rs").read_text()
    text = replace_once(
        text,
        '    ensure!(rep2_err.contains("InstructionError") && !rep2_err.contains("AlreadyProcessed"));',
        '''    let is_nullifier_consumed = rep2_err.contains("Custom(1095966758)")
        || rep2_err.contains("0x41532026")
        || rep2_err.contains("1095966758");
    ensure!(
        rep2_err.contains("InstructionError")
            && !rep2_err.contains("AlreadyProcessed")
            && is_nullifier_consumed,
        "step 3 replay expected NullifierAlreadyConsumed (0x41532026 / Custom(1095966758)), got {rep2_err}"
    );
    println!("[replay] step3 SPL withdrawal: NullifierAlreadyConsumed (Custom(1095966758) / 0x41532026) confirmed");''',
        "chain step 3 replay error code",
    )
    out_path.write_text(text)
else:
    sys.exit("Usage: witness_sol.py lifecycle|chain OUT_PATH")
