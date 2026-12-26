"""Apply only to a private copy of the PIN-6 host harness."""
from hashlib import sha256
from pathlib import Path
import sys


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(path)
    return data.decode()


def once(s, old, new):
    if s.count(old) != 1:
        raise ValueError(old)
    return s.replace(old, new)


def main(root, mode):
    crate = root / "stage/proofs/emission/r1-cost-probe"
    binary = crate / "src/bin/v2_pin6_worst_cu.rs"
    prover = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
    manifest = crate / "Cargo.toml"
    src = checked(binary, "2427a6efebf7fcc34db6e973383cb627f17bac5d9c4802aeb9dbc3c95488644d")
    helper = checked(prover, "12d59c2dbbad3487f6d4998a621b895b71949c7ace9acf8921af61c355ac19c6")
    checked(crate / "Cargo.lock", "a68a3e821c5be0a3e2ef63a5664360e2e050f421f15df2f0393f3906a494b3e1")
    checked(manifest, "e531f2e72a8e92b54df6c89815169fe80dcdc4dfac3ea9402a66ef8f1c554b96")
    cargo = once(manifest.read_text(), 'litesvm = "=0.16.0"',
                 'litesvm = { version = "=0.16.0", features = ["register-tracing"] }')
    start = src.index("        let path = std::env::var_os")
    end = src.index("    })", start)
    src = src[:start] + """        solana_keypair::Keypair::new_from_array([91u8; 32])
""" + src[end:]
    src = once(src, "        let strict_res =", """        std::env::set_var("SBF_TRACE_DIR", format!("traces/{label}"));
        let strict_res =""")
    src = once(src, ".map(|m| m.compute_units_consumed)", """.map(|m| {
                for line in m.logs.iter().filter(|s| s.contains(" consumed ")) {
                    println!("{}", line);
                }
                m.compute_units_consumed
            })""")
    src = once(src, '"proof_sha256": sha_hex(proof),', '''"queries": prep.queries,
        "proof_sha256": sha_hex(proof),''')
    mint_scan = mode == "mint"
    if mode != "original":
        helper = once(helper, "(usize, WorstCaseProofResult, WorstCaseProofResult)",
                      "Vec<WorstCaseProofResult>")
        helper = helper[:helper.index("    let max_res = assemble(max_hit.0")] + """
    valid_hits.into_iter().map(|(h, ranks)| assemble(h, ranks)).collect()
}
"""
        src = src[:src.index("    // 1. Standard SPL")] + """
    let setup = CaseSetup::new(127, 0x24_00_02_7f)?;
    let hits = f5w24_prover::prove_f5w24_worst_case(
        &setup.stmt, &setup.trace, HOST_HASH, &[1u8; 32], max_trials, 2,
    ).map_err(|e| anyhow!("rollover: {e:?}"))?;
    for hit in hits {
        measure(&format!("rollover_{}", hit.counter), &setup, &hit.proof, false, true, true)?;
    }
    let out = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "verifier_elf_sha256": sha_hex(&verifier_elf),
        "max_trials_per_case": max_trials,
        "cases": results,
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\\n")?;
    Ok(())
}
"""
        prover.write_text(helper)
    if mint_scan:
        src = once(src, "const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);", """
fn test_mint() -> Pubkey {
    static VALUE: std::sync::OnceLock<Pubkey> = std::sync::OnceLock::new();
    *VALUE.get_or_init(|| {
        let bump = |mint: Pubkey| {
            let master = pool_v1_pair_forest_master_address(&POOL, &mint).0;
            pool_v1_vault_authority_address(&POOL, &master).1
        };
        let baseline = bump(Pubkey::new_from_array([0x42;32]));
        let mut counts = [0usize; 256];
        let mut selected = (255, 0, Pubkey::default());
        for id in 0u32..65536 {
            let mut bytes = [0x42;32];
            bytes[..4].copy_from_slice(&id.to_le_bytes());
            let mint = Pubkey::new_from_array(bytes);
            let b = bump(mint);
            counts[b as usize] += 1;
            if b < selected.0 { selected = (b, id, mint); }
        }
        println!("baseline={baseline} bump={} id={} mint={} counts={:?}",
            selected.0, selected.1, selected.2, &counts[selected.0 as usize..]);
        selected.2
    })
}""")
        src = src.replace("MINT", "test_mint()")
        src = once(src, 'format!("traces/{label}")', 'format!("failed/{label}")')
        src = once(src, 'let diag = setup.run_litesvm', '''
                ensure!(e.contains("ComputationalBudgetExceeded") || e.contains("exceeded CUs") ||
                        e.contains("exceeded CUs meter"), "unexpected error {e}");
                std::env::set_var("SBF_TRACE_DIR", format!("failed_exact/{label}"));
                let exact = setup.run_litesvm(&pool_elf, &verifier_elf, &noop_elf, proof, adapter_only, rollover, prefund_marker, 1_300_000);
                let reason = exact.expect_err("payment succeeded at 1,300,000");
                ensure!(reason.contains("ComputationalBudgetExceeded") ||
                        reason.contains("exceeded CUs"), "unexpected error {reason}");
                println!("{} rejected at 1299999 and 1300000", label);
                std::env::set_var("SBF_TRACE_DIR", format!("traces/{label}"));
                let diag = setup.run_litesvm''')
        src = once(src, 'format!("rollover_{}"', 'format!("mint_{}"')
        src = once(src, '    let hits =', '''    println!("master={} authority={} bump={}", setup.master_key, setup.auth_key, setup.vault_auth_bump);
    let (fixture, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(
        &setup.stmt, &setup.trace, Variant::S2, HOST_HASH, &[1u8; 32],
    ).map_err(|e| anyhow!("fixture: {e:?}"))?;
    measure("mint_fixture", &setup, &fixture, false, true, true)?;
    let hits =''')
    manifest.write_text(cargo)
    binary.write_text(src)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[2] not in ("original", "rollover", "mint"):
        sys.exit("usage: overlay.py HARNESS_COPY original|rollover|mint")
    main(Path(sys.argv[1]), sys.argv[2])
