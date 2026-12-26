"""Measure PIN-6 from initialisation with the SPL mint selected by overlay.py."""
from pathlib import Path
import sys
from overlay import checked, once

path = (Path(sys.argv[1]) / "stage/proofs/emission/r1-cost-probe/src/bin"
        / "v2_pin6_lifecycle_matrix.rs")
s = checked(path, "bd6074c2b217289bb3ecbb8c9b7561f2f9ea8f30697f7e4e04bf7ce4dc7c8f66")
s = once(s, "const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);",
         """const MINT: Pubkey = {
    let mut bytes = [0x42;32];
    bytes[0] = 0x72;
    bytes[1] = 0xfa;
    bytes[2] = 0;
    bytes[3] = 0;
    Pubkey::new_from_array(bytes)
};""")
s = once(s, "const STRICT_LIMIT: u32 = 1_299_999;", "const STRICT_LIMIT: u32 = 1_400_000;")
s = once(s, "let dep_auth = Keypair::new();", "let dep_auth = Keypair::new_from_array([92;32]);")
s = s[:s.index("        let path = std::env::var_os")] + """        Keypair::new_from_array([91;32])
""" + s[s.index("    })", s.index("        let path = std::env::var_os")):]
s = once(s, "    let mut s = LiteSVM::new()", """    if !native { ensure!(vault_auth_bump == 241); }
    let mut s = LiteSVM::new()""")
s = once(s, "        let (cu, tx_bytes, ret_data) =", """
        let mut rejected = Vec::new();
        if !native && withdrawal && fee > 0 {
            let protected = [master_key, ckpt0_key, lane_key, page_key, marker_key, vault_key, PAYOUT, DEST];
            let before: Vec<_> = protected.iter().map(|k| s.get_account(&addr(*k))).collect();
            for limit in [1_299_999, 1_300_000] {
                let mut budget = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
                budget.compute_unit_limit = u64::from(limit);
                budget.heap_size = 256 * 1024;
                let mut copy = s.clone().with_compute_budget(budget);
                let result = send_signed_tx(&mut copy, &[carrier_ix.clone(), pool_ix.clone()], &[signer()], limit);
                let err = result.unwrap_err().to_string();
                ensure!(err.contains("ComputationalBudgetExceeded") || err.contains("exceeded CUs"), "{err}");
                let after: Vec<_> = protected.iter().map(|k| copy.get_account(&addr(*k))).collect();
                ensure!(before == after);
                rejected.push(limit);
            }
        }
        let (cu, tx_bytes, ret_data) =""")
s = once(s, '            "transaction_cu": cu,', '''            "transaction_cu": cu,
            "rejected_cu_limits_unchanged": rejected,''')
if len(sys.argv) == 3 and sys.argv[2] == "baseline":
    s = s[:s.index("const MINT:")] + "const MINT: Pubkey = Pubkey::new_from_array([0x42;32]);\n" + s[s.index("const REGISTRY:"):]
    s = once(s, "vault_auth_bump == 241", "vault_auth_bump == 254")
    s = once(s, "if !native && withdrawal && fee > 0 {", "if vault_auth_bump == 241 && !native && withdrawal && fee > 0 {")
s = once(s, "        let (cu, tx_bytes, ret_data) =", """
        let trace = std::env::var_os("SBF_TRACE_DIR").map(std::path::PathBuf::from);
        if let Some(d) = &trace {
            fs::rename(d, d.with_file_name(format!("before-{case_name}")))?;
        }
        let (cu, tx_bytes, ret_data) =""")
s = once(s, "        // Verify exact 888-byte", """        if let Some(d) = trace {
            fs::rename(&d, d.with_file_name(&case_name))?;
        }
        // Verify exact 888-byte""")
path.write_text(s)
