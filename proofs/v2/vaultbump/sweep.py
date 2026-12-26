"""Measure every rank-valid full-capacity rollover from the PIN-6 search."""
from pathlib import Path
from harness import BIN, PINS, checked, once, span, master, signer, strict
from matrix import select_mint, REGISTRY
import sys

prover = Path("harness/crates/aspis-r1-cost-probe/src/f5w24_prover.rs")
helper = checked(prover, "12d59c2dbbad3487f6d4998a621b895b71949c7ace9acf8921af61c355ac19c6")
helper = once(helper, "(usize, WorstCaseProofResult, WorstCaseProofResult)", "Vec<WorstCaseProofResult>")
helper = span(helper, "    let min_hit = valid_hits.first()", "    let mut assemble", "")
helper = helper[:helper.index("    let max_res = assemble(max_hit.0")] + """
    valid_hits.into_iter().map(|(h, ranks)| assemble(h, ranks)).collect()
}
"""
path = BIN / "v2_pin6_worst_cu.rs"
s = checked(Path(sys.argv[1]) / path, PINS["worst_cu"])
s = select_mint(strict(master(signer(s), "self.vault_auth_bump")))
s = once(s, "        limit: u32,", "        limit: u32,\n        v1: bool,")
s = once(s, "flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT\n                    |",
         "flags: (if v1 { 0 } else { POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT }) |")
v1 = REGISTRY[REGISTRY.index("    let (reg_key,"):].replace("&master_key", "&self.master_key")
v1 = v1.replace("master_key.to_bytes()", "self.master_key.to_bytes()").replace("POLICY", "[7; 32]")
v1 = v1.replace("(reg_key, ent_key, reg_bytes.to_vec(), ent_bytes.to_vec())",
                """(self.reg_v2_key, self.ent_v2_key, encode_verifier_registry_v2(&reg).unwrap().to_vec(),
         encode_verifier_registry_entry_v2(&ent).unwrap().to_vec())""")
s = span(s, "        put(&mut s, self.reg_v2_key", "        put(&mut s, PROOF_KEY", v1 + """
        put(&mut s, reg_key, REGISTRY, reg_bytes)?;
        put(&mut s, ent_key, REGISTRY, ent_bytes)?;
""")
s = s.replace("meta(self.reg_v2_key,", "meta(reg_key,").replace("meta(self.ent_v2_key,", "meta(ent_key,")
s = once(s, "vec![0x33u8; 400]", 'vec![0x33u8; std::env::var("SIZE").unwrap().parse::<usize>().unwrap()]')
s = once(s, "        let strict_res =", "        for v1 in [false, true] {\n        let strict_res =")
s = once(s, "prefund_marker, STRICT_LIMIT);", "prefund_marker, STRICT_LIMIT, v1);")
s = once(s, '"case": label,', '"case": label, "registry": if v1 { 1 } else { 2 },')
s = once(s, '"proof_sha256": sha_hex(proof),', '"queries": prep.queries, "proof_sha256": sha_hex(proof),')
s = s[:s.index("        Ok(())\n    };\n\n    // 1. Standard SPL")] + """
        }
        Ok(())
    };

    let setup = CaseSetup::new(127, 0x24_00_02_7f)?;
    ensure!(setup.vault_auth_bump.to_string() == std::env::var("BUMP")?);
    let (fixture, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(
        &setup.stmt, &setup.trace, Variant::S2, HOST_HASH, &[1u8; 32],
    ).map_err(|e| anyhow!("fixture: {e:?}"))?;
    measure("fixture", &setup, &fixture, false, true, true)?;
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
        "bump": setup.vault_auth_bump,
        "carrier_bytes": setup.carrier_data.len(),
        "cases": results,
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\\n")?;
    Ok(())
}
"""
path.write_text(s)
prover.write_text(helper)
