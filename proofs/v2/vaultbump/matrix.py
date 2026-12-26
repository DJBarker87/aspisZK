"""Extend the signed PIN-6 lifecycle with both registry layouts and custody faults."""
from harness import BIN, PINS, checked, once, signer

MINT = """
fn mint() -> Pubkey {
    let mut bytes = [0x42; 32];
    if std::env::var("BUMP").unwrap() == "241" {
        bytes[..4].copy_from_slice(&64114u32.to_le_bytes());
    }
    Pubkey::new_from_array(bytes)
}
"""

REGISTRY = """
    let v1 = std::env::var("REG").unwrap() == "1";
    let (reg_key, ent_key, reg_bytes, ent_bytes) = if v1 {
        let (rk, rb) = aspis_pool::registry::pool_v1_verifier_registry_address(&REGISTRY, &master_key);
        let (ek, eb) = aspis_pool::registry::pool_v1_verifier_entry_address(
            &REGISTRY, &master_key, &PROFILE, &RELEASE);
        let r = encode_verifier_registry_v1(&VerifierRegistryV1 {
            bump: rb, flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: master_key.to_bytes(), authority: [0; 32], policy_binding: POLICY,
            generation: 1, minimum_activation_delay_slots: 1,
        }).unwrap();
        let e = encode_verifier_registry_entry_v1(&VerifierRegistryEntryV1 {
            bump: eb, status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: master_key.to_bytes(), verifier_program: VERIFIER.to_bytes(),
            profile_binding: PROFILE, release_binding: RELEASE,
            activation_slot: 0, retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: POLICY,
        }).unwrap();
        (rk, ek, r.to_vec(), e.to_vec())
    } else {
        (reg_key, ent_key, reg_bytes.to_vec(), ent_bytes.to_vec())
    };
"""

REJECT = """
fn change(s: &mut LiteSVM, key: Pubkey, offset: usize, byte: u8) {
    let mut a = s.get_account(&addr(key)).unwrap();
    assert_ne!(a.data[offset], byte);
    a.data[offset] = byte;
    s.set_account(addr(key), a).unwrap();
}

// Snapshot every instruction account except the transaction fee payer.
fn reject(name: &str, mut copy: LiteSVM, ixs: &[Instruction], signers: &[&Keypair],
          expected: PoolV1ProgramError) -> Result<()> {
    let snapshot = |s: &LiteSVM| ixs.iter().flat_map(|ix| ix.accounts.iter())
        .filter(|a| a.pubkey != signers[0].pubkey())
        .map(|a| s.get_account(&a.pubkey)).collect::<Vec<_>>();
    copy.expire_blockhash();
    let before = snapshot(&copy);
    let err = send_signed_tx(&mut copy, ixs, signers, STRICT_LIMIT)
        .expect_err(name).to_string();
    ensure!(err.contains(&format!("Custom({})", expected as u32))
        && !err.contains(&format!("{} invoke [2]", VERIFIER)), "{name}: {err}");
    ensure!(snapshot(&copy) == before, "{name} changed state");
    println!("REJECT {name} {expected:?} unchanged");
    Ok(())
}
"""

INIT = """
    let stored = if native { 0 } else { vault_auth_bump };
    let derive = |b: u8| Pubkey::create_program_address(
        &[POOL_V1_VAULT_AUTHORITY_SEED, master_key.as_ref(), &[b]], &POOL);
    let alt = (0..vault_auth_bump).rev().find(|&b| derive(b).is_ok()).unwrap();
    let bad = (0..=255).find(|&b| derive(b).is_err()).unwrap();
    if !native {
        ensure!(stored.to_string() == std::env::var("BUMP")?);
        let mut pre = s.clone();
        put(&mut pre, vault_key, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000,
            token_acct_data(MINT, auth_key, 0))?;
        let mut wrong = pre.clone();
        let mut acct = wrong.get_account(&addr(vault_key)).unwrap();
        acct.data[32..64].copy_from_slice(derive(alt).unwrap().as_ref());
        wrong.set_account(addr(vault_key), acct).unwrap();
        reject("init_vault_authority", wrong, &[init_ix.clone()], &[signer()],
               PoolV1ProgramError::UnsupportedTokenConfiguration)?;
        send_signed_tx(&mut pre, &[init_ix.clone()], &[signer()], STRICT_LIMIT)?;
        ensure!(pre.get_account(&addr(master_key)).unwrap().data[50] == stored);
    }
"""

DEPOSIT = """
        if !native && total_deposited_units == 0 {
            for (name, b) in [("deposit_curve", bad), ("deposit_other_pda", alt)] {
                let mut copy = s.clone();
                change(&mut copy, master_key, 50, b);
                reject(name, copy, &[ix.clone()], &signers_vec, PoolV1ProgramError::InvalidVaultAuthority)?;
            }
        }
"""

PAYMENT = """
        if !native && has_custody {
            let kind = if withdrawal { "withdrawal" } else { "fee" };
            let check = |name: &str, copy: LiteSVM, ix: Instruction, error| {
                reject(&format!("{kind}_{fee}_{name}"), copy, &[carrier_ix.clone(), ix], &[signer()], error)
            };
            use PoolV1ProgramError::*;
            let auth_idx = if withdrawal { 14 } else { 13 };
            ensure!(pool_ix.accounts[auth_idx].pubkey == addr(auth_key));
            let hint = pool_ix.data.len() - 2;
            for (name, b) in [("master_curve", bad), ("master_other_pda", alt)] {
                let mut copy = s.clone();
                change(&mut copy, master_key, 50, b);
                check(name, copy, pool_ix.clone(), InvalidVaultAuthority)?;
            }
            let mut ix = pool_ix.clone();
            ix.data[hint] = alt;
            check("hint", s.clone(), ix, InvalidVaultAuthority)?;
            let mut ix = pool_ix.clone();
            ix.accounts[auth_idx].pubkey = addr(derive(alt).unwrap());
            check("key", s.clone(), ix, InvalidVaultAuthority)?;
            let mut ix = pool_ix.clone();
            ix.accounts[auth_idx].is_writable = true;
            check("writable", s.clone(), ix, InvalidVaultAuthority)?;
            for (name, owner, data) in [("owner", POOL, vec![]), ("data", SYSTEM, vec![1])] {
                let mut copy = s.clone();
                put(&mut copy, auth_key, owner, 10_000_000, data)?;
                check(name, copy, pool_ix.clone(), InvalidVaultAuthority)?;
            }
            let mut copy = s.clone();
            let mut account = copy.get_account(&addr(vault_key)).unwrap();
            account.data[32..64].copy_from_slice(derive(alt).unwrap().as_ref());
            copy.set_account(addr(vault_key), account).unwrap();
            check("token_owner", copy, pool_ix.clone(), InvalidTokenAccount)?;
            if withdrawal && fee > 0 {
                for (name, key, offset, err) in [
                    ("version", master_key, 4, InvalidAccountType),
                    ("binding", master_key, 20, InvalidAccountType),
                    ("reserved", master_key, 51, InvalidAccountType),
                    ("registry_bump", reg_key, if v1 { 6 } else { 7 }, InvalidVerifierRegistryAddress),
                    ("entry_bump", ent_key, if v1 { 7 } else { 312 }, InvalidVerifierEntryAddress),
                ] {
                    let mut copy = s.clone();
                    let byte = copy.get_account(&addr(key)).unwrap().data[offset];
                    change(&mut copy, key, offset, byte ^ 1);
                    check(name, copy, pool_ix.clone(), err)?;
                }
            }
        }
"""


def select_mint(s):
    import re
    s = once(s, "const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);", MINT)
    return re.sub(r"\bMINT\b", "mint()", s)


def main():
    path = BIN / "v2_pin6_lifecycle_matrix.rs"
    s = signer(checked(path, PINS["lifecycle_matrix"]))
    s = once(s, "let dep_auth = Keypair::new();", "let dep_auth = Keypair::new_from_array([92;32]);")
    s = once(s, "struct DepositedNote", REJECT + "\nstruct DepositedNote")
    for marker, code in [
        ("    put(&mut s, reg_key,", REGISTRY),
        ("    let (init_cu, _, _)", INIT),
        ("        let (cu, _, _) = send_signed_tx(s, &[ix]", DEPOSIT),
        ("        // V2-PIN-6 expiry cases", PAYMENT),
    ]:
        s = once(s, marker, code + marker)
    s = once(s, "flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT\n                |",
             "flags: (if v1 { 0 } else { POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT }) |")
    s = once(s, "m_after_init.initialized_lane_mask == 0xFF",
             "m_after_init.vault_authority_bump == stored && m_after_init.initialized_lane_mask == 0xFF")
    for i in (0, 1):
        marker = f'    println!("  [{{asset_label}}] AS2C checkpoint {i} OK'
        s = once(s, marker, "    ensure!(s.get_account(&addr(master_key)).unwrap().data[50] == stored);\n" + marker)
    s = once(s, '"preseeded_pool_state": false,', '''"preseeded_pool_state": false,
        "registry": std::env::var("REG")?,
        "spl_bump": std::env::var("BUMP")?,''')
    path.write_text(select_mint(s))


if __name__ == "__main__":
    main()
