#!/usr/bin/env python3
"""Derive the POOLCAP signed negative suite from the V2-PIN-6..9 negative suite.

usage: make_cap_negative.py SRC/v2_pin6_negative.rs OUT/v2_poolcap_negative.rs

Every existing test is kept unchanged except that each `AS2D` instruction sent to the Pool gets the
pool's deposit-limits PDA appended as its last account (limits unset), which is the POOLCAP account
list. A new section 8 adds the deposit-limit and `AS2L` tests: each negative mutates one condition,
expires the blockhash, requires a rejection inside the program with the expected code and checks
that every protected account is byte-identical.
"""
from pathlib import Path
import sys

src, out = map(Path, sys.argv[1:])
t = src.read_text()


def once(old: str, new: str) -> None:
    global t
    assert t.count(old) == 1, old[:80]
    t = t.replace(old, new)


once("//! Comprehensive signed LiteSVM negative & positive test suite for Aspis V2-PIN-6 (Option B3):",
     "//! POOLCAP negative suite (derived by docs/v2-128/poolcap/make_cap_negative.py from the V2-PIN-6 suite):")

HELPERS = r'''
// ============================ POOLCAP helpers ============================
static RAW: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
const LIMITS_SEED: &[u8] = b"aspis-deposit-limits";
const E_PAUSED: u32 = 0x4153_2040;
const E_ABOVE: u32 = 0x4153_2041;
const E_TOTAL: u32 = 0x4153_2042;
const E_LIMITS_ACCT: u32 = 0x4153_2043;
const E_AUTH: u32 = 0x4153_2044;
const E_REVOKED: u32 = 0x4153_2045;
fn limits_pda(master: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(&[LIMITS_SEED, master.as_ref()], &POOL).0
}
fn programdata_key() -> Pubkey {
    Pubkey::find_program_address(&[POOL.as_ref()], &solana_program::bpf_loader_upgradeable::id()).0
}
fn cap_fix(ixs: &[Instruction]) -> Vec<Instruction> {
    ixs.iter().map(|ix| {
        let mut ix = ix.clone();
        if !RAW.load(std::sync::atomic::Ordering::Relaxed)
            && ix.program_id == addr(POOL) && ix.data.len() >= 4 && &ix.data[..4] == b"AS2D"
        {
            let master = Pubkey::new_from_array(ix.accounts[0].pubkey.to_bytes());
            ix.accounts.push(meta(limits_pda(&master), false, false));
        }
        ix
    }).collect()
}
fn as2l_ix(master: Pubkey, auth: Pubkey, paused: bool, max_dep: u64, max_tot: u64) -> Instruction {
    let mut data = vec![0u8; 24];
    data[0..4].copy_from_slice(b"AS2L");
    data[4] = 1;
    data[5] = paused as u8;
    data[8..16].copy_from_slice(&max_dep.to_le_bytes());
    data[16..24].copy_from_slice(&max_tot.to_le_bytes());
    Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(master, false, false),
            meta(limits_pda(&master), false, true),
            meta(auth, true, true),
            meta(programdata_key(), false, false),
            meta(SYSTEM, false, false),
        ],
        data,
    }
}
fn set_programdata_authority(s: &mut LiteSVM, auth: Option<Pubkey>) {
    let k = addr(programdata_key());
    let mut a = s.get_account(&k).expect("programdata");
    a.data[12] = auth.is_some() as u8;
    a.data[13..45].copy_from_slice(&auth.map(|p| p.to_bytes()).unwrap_or([0; 32]));
    s.set_account(k, a).unwrap();
}
fn fund(s: &mut LiteSVM, k: Pubkey, lamports: u64) {
    s.set_account(addr(k), Account { lamports, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
}
'''
once("fn send_signed_multi(", HELPERS + "\nfn send_signed_multi(")
once("""    ixs: &[Instruction],
) -> Result<u64, String> {
    s.expire_blockhash();""", """    ixs: &[Instruction],
) -> Result<u64, String> {
    let fixed = cap_fix(ixs);
    let ixs = &fixed[..];
    s.expire_blockhash();""")

SECTION = r'''
    // ==================== 8. POOLCAP: DEPOSIT LIMITS, PAUSE AND AS2L ====================
    {
        let admin = Keypair::new_from_array([93; 32]);
        let admin_pk = Pubkey::new_from_array(admin.pubkey().to_bytes());
        let mallory = Keypair::new_from_array([95; 32]);
        let mallory_pk = Pubkey::new_from_array(mallory.pubkey().to_bytes());
        let lim_sol = limits_pda(&sol_master);
        let lim_spl = limits_pda(&spl_master);
        let unit_sol = 1_000_000u64;
        let unit_spl = 1_000u64;
        let dep_sol_base = u64::from(dep_amount) * unit_sol;
        let dep_spl_base = u64::from(dep_amount) * unit_spl;
        let code = |e: &str, c: u32| e.contains(&format!("Custom({c})"));
        let sol_world = |authority: Option<Pubkey>| -> Result<LiteSVM> {
            let mut s = make_svm(&pool_elf, &payer)?;
            send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
            fund(&mut s, admin_pk, 10_000_000_000);
            fund(&mut s, mallory_pk, 10_000_000_000);
            set_programdata_authority(&mut s, authority);
            Ok(s)
        };
        let set = |s: &mut LiteSVM, master: Pubkey, p: bool, d: u64, tot: u64| -> Result<u64> {
            send_signed_multi(s, &[&payer, &admin], &[as2l_ix(master, admin_pk, p, d, tot)]).map_err(|e| anyhow!("AS2L: {e}"))
        };
        let mut sol_prot: Vec<Pubkey> = sol_dep_prot.to_vec();
        sol_prot.push(lim_sol);
        let mut spl_prot: Vec<Pubkey> = spl_dep_prot.to_vec();
        spl_prot.push(lim_spl);
        let sol_spendable = |s: &LiteSVM| s.get_account(&addr(sol_vault)).unwrap().lamports - 890_880;

        // Unset (uninitialised PDA) = PIN-9 behaviour: genesis + same page with the limits PDA appended.
        {
            let mut s = sol_world(Some(admin_pk))?;
            ensure!(s.get_account(&addr(lim_sol)).is_none());
            let cu = send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_unset_native_genesis_ok", cu);
            let cu = send_signed(&mut s, &payer, same_page_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_unset_native_same_page_ok", cu);
        }
        // Prefunded (System-owned, no data) limits PDA is still "unset" and AS2L still creates it.
        {
            let mut s = sol_world(Some(admin_pk))?;
            fund(&mut s, lim_sol, 5_000);
            let cu = send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_prefunded_pda_unset_deposit_ok", cu);
            let cu = set(&mut s, sol_master, false, 0, 0)?;
            ensure!(s.get_account(&addr(lim_sol)).unwrap().owner == addr(POOL));
            log.record_pos("cap_as2l_create_prefunded_pda_ok", cu);
        }
        // Single-deposit limit on genesis: over (limit = amount - 1 lamport) rejected, at limit accepted.
        {
            let mut s = sol_world(Some(admin_pk))?;
            let before_master = s.get_account(&addr(sol_master));
            let before_lanes: Vec<_> = sol_lanes.iter().map(|k| s.get_account(&addr(*k))).collect();
            let before_vault = s.get_account(&addr(sol_vault));
            let cu = set(&mut s, sol_master, false, dep_sol_base - 1, 0)?;
            log.record_pos("cap_as2l_create_ok", cu);
            ensure!(s.get_account(&addr(sol_master)) == before_master
                && sol_lanes.iter().map(|k| s.get_account(&addr(*k))).collect::<Vec<_>>() == before_lanes
                && s.get_account(&addr(sol_vault)) == before_vault, "AS2L changed a pool account other than the limits PDA");
            log.record_pos("cap_as2l_writes_only_limits_pda", 0);
            let lim = s.get_account(&addr(lim_sol)).unwrap();
            ensure!(lim.data.len() == 64 && &lim.data[0..4] == b"ASDL" && lim.data[6] == 0
                && u64::from_le_bytes(lim.data[40..48].try_into().unwrap()) == dep_sol_base - 1);
            let e = log.record_neg_multi("cap_native_genesis_over_single_limit", &mut s, &[&payer], &[base_sol_dep.clone()], &sol_prot)?;
            ensure!(code(&e, E_ABOVE), "{e}");
            let cu = set(&mut s, sol_master, false, dep_sol_base, 0)?;
            log.record_pos("cap_as2l_update_ok", cu);
            let cu = send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_native_genesis_at_single_limit_ok", cu);
            set(&mut s, sol_master, false, dep_sol_base + 1, 0)?;
            let cu = send_signed(&mut s, &payer, same_page_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_native_same_page_under_single_limit_ok", cu);
        }
        // Pool total on the same page: over by one lamport rejected, exactly at the cap accepted.
        {
            let mut s = sol_world(Some(admin_pk))?;
            send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            let now = sol_spendable(&s);
            set(&mut s, sol_master, false, 0, now + dep_sol_base - 1)?;
            let e = log.record_neg_multi("cap_native_same_page_over_total", &mut s, &[&payer], &[same_page_sol_dep.clone()], &sol_prot)?;
            ensure!(code(&e, E_TOTAL), "{e}");
            set(&mut s, sol_master, false, 0, now + dep_sol_base)?;
            let cu = send_signed(&mut s, &payer, same_page_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            ensure!(sol_spendable(&s) == now + dep_sol_base);
            log.record_pos("cap_native_same_page_at_total_ok", cu);
        }
        // Pause.
        {
            let mut s = sol_world(Some(admin_pk))?;
            set(&mut s, sol_master, true, 0, 0)?;
            let e = log.record_neg_multi("cap_native_genesis_paused", &mut s, &[&payer], &[base_sol_dep.clone()], &sol_prot)?;
            ensure!(code(&e, E_PAUSED), "{e}");
            set(&mut s, sol_master, false, 0, 0)?;
            let cu = send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_native_unpaused_ok", cu);
        }
        // Wrong or missing limits account (R5).
        {
            let mut s = sol_world(Some(admin_pk))?;
            set(&mut s, sol_master, true, 0, 0)?; // paused: a bypass would deposit
            RAW.store(true, std::sync::atomic::Ordering::Relaxed);
            let e = log.record_neg_multi("cap_native_limits_account_omitted", &mut s, &[&payer], &[base_sol_dep.clone()], &sol_prot)?;
            ensure!(!code(&e, E_PAUSED), "{e}");
            let lim_copy = Pubkey::new_from_array([0x63; 32]);
            let img = s.get_account(&addr(lim_sol)).unwrap();
            s.set_account(addr(lim_copy), Account { lamports: img.lamports, data: { let mut d = img.data.clone(); d[6] = 0; d }, owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
            for (name, key, want) in [
                ("cap_native_limits_system_account", EXTRA_KEY, E_LIMITS_ACCT),
                ("cap_native_limits_unpaused_copy_elsewhere", lim_copy, E_LIMITS_ACCT),
                ("cap_native_limits_of_other_master", lim_spl, E_LIMITS_ACCT),
                ("cap_native_limits_is_vault", sol_vault, E_LIMITS_ACCT),
            ] {
                let mut ix = base_sol_dep.clone();
                ix.accounts.push(meta(key, false, false));
                let e = log.record_neg_multi(name, &mut s, &[&payer], &[ix], &sol_prot)?;
                ensure!(code(&e, want), "{name}: {e}");
            }
            let mut ix = base_sol_dep.clone();
            ix.accounts.push(meta(lim_sol, false, false));
            ix.accounts.push(meta(EXTRA_KEY, false, false));
            let e = log.record_neg_multi("cap_native_trailing_account_after_limits", &mut s, &[&payer], &[ix], &sol_prot)?;
            ensure!(!code(&e, E_PAUSED), "{e}");
            let mut ix = base_sol_dep.clone();
            ix.accounts.insert(3, meta(lim_sol, false, false));
            log.record_neg_multi("cap_native_limits_not_last", &mut s, &[&payer], &[ix], &sol_prot)?;
            RAW.store(false, std::sync::atomic::Ordering::Relaxed);
            // A tampered image at the real PDA (invalid flag byte) is rejected, not read as unset.
            let mut a = s.get_account(&addr(lim_sol)).unwrap();
            a.data[6] = 2;
            s.set_account(addr(lim_sol), a).unwrap();
            let e = log.record_neg_multi("cap_native_limits_malformed_image", &mut s, &[&payer], &[base_sol_dep.clone()], &sol_prot)?;
            ensure!(code(&e, E_LIMITS_ACCT), "{e}");
        }
        // SPL pool: single limit and total cap in token base units, pause.
        {
            let mut s = prep_spl_pool(1_000_000)?;
            fund(&mut s, admin_pk, 10_000_000_000);
            set_programdata_authority(&mut s, Some(admin_pk));
            set(&mut s, spl_master, false, dep_spl_base - 1, 0)?;
            let e = log.record_neg_multi("cap_spl_genesis_over_single_limit", &mut s, &[&payer, &dep_auth], &[spl_dep_genesis_ix.clone()], &spl_prot)?;
            ensure!(code(&e, E_ABOVE), "{e}");
            set(&mut s, spl_master, false, dep_spl_base, dep_spl_base)?;
            let cu = send_signed_multi(&mut s, &[&payer, &dep_auth], &[spl_dep_genesis_ix.clone()]).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_spl_genesis_at_both_limits_ok", cu);
            let e = log.record_neg_multi("cap_spl_same_page_over_total", &mut s, &[&payer, &dep_auth], &[spl_dep_same_ix.clone()], &spl_prot)?;
            ensure!(code(&e, E_TOTAL), "{e}");
            set(&mut s, spl_master, true, 0, 0)?;
            let e = log.record_neg_multi("cap_spl_same_page_paused", &mut s, &[&payer, &dep_auth], &[spl_dep_same_ix.clone()], &spl_prot)?;
            ensure!(code(&e, E_PAUSED), "{e}");
            set(&mut s, spl_master, false, 0, 2 * dep_spl_base)?;
            let cu = send_signed_multi(&mut s, &[&payer, &dep_auth], &[spl_dep_same_ix.clone()]).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_spl_same_page_at_total_ok", cu);
        }
        // AS2L single-condition rejections (protected: the limits PDA and every pool account).
        {
            let mut prot: Vec<Pubkey> = vec![lim_sol, sol_master, sol_vault];
            prot.extend(sol_lanes);
            let good = as2l_ix(sol_master, admin_pk, true, 1, 2);
            let mut s = sol_world(Some(admin_pk))?;
            let e = log.record_neg_multi("cap_as2l_non_authority_signer", &mut s, &[&payer, &mallory],
                &[as2l_ix(sol_master, mallory_pk, true, 0, 0)], &prot)?;
            ensure!(code(&e, E_AUTH), "{e}");
            let mut ix = good.clone();
            ix.accounts[2] = meta(admin_pk, false, true);
            let e = log.record_neg_multi("cap_as2l_authority_not_signer", &mut s, &[&payer], &[ix], &prot)?;
            ensure!(code(&e, E_AUTH), "{e}");
            for (name, idx, key, w, want) in [
                ("cap_as2l_wrong_programdata", 3usize, EXTRA_KEY, false, Some(E_AUTH)),
                ("cap_as2l_programdata_of_registry", 3, Pubkey::find_program_address(&[REGISTRY.as_ref()], &solana_program::bpf_loader_upgradeable::id()).0, false, Some(E_AUTH)),
                ("cap_as2l_wrong_limits_address", 1, EXTRA_KEY, true, Some(E_LIMITS_ACCT)),
                ("cap_as2l_limits_of_other_master", 1, lim_spl, true, Some(E_LIMITS_ACCT)),
                ("cap_as2l_wrong_master", 0, EXTRA_KEY, false, None),
                ("cap_as2l_wrong_system_program", 4, EXTRA_KEY, false, None),
            ] {
                let mut ix = good.clone();
                ix.accounts[idx] = meta(key, false, w);
                let e = log.record_neg_multi(name, &mut s, &[&payer, &admin], &[ix], &prot)?;
                if let Some(c) = want { ensure!(code(&e, c), "{name}: {e}"); }
            }
            for (name, f) in [
                ("cap_as2l_limits_not_writable", (|ix: &mut Instruction| ix.accounts[1].is_writable = false) as fn(&mut Instruction)),
                ("cap_as2l_master_writable", |ix| ix.accounts[0].is_writable = true),
                ("cap_as2l_payer_not_writable_on_create", |ix| ix.accounts[2].is_writable = false),
                ("cap_as2l_short_accounts", |ix| { ix.accounts.pop(); }),
                ("cap_as2l_trailing_account", |ix| ix.accounts.push(meta(EXTRA_KEY, false, false))),
                ("cap_as2l_duplicate_accounts", |ix| ix.accounts[4] = ix.accounts[3].clone()),
                ("cap_as2l_short_data", |ix| { ix.data.pop(); }),
                ("cap_as2l_trailing_data", |ix| ix.data.push(0)),
                ("cap_as2l_wrong_version", |ix| ix.data[4] = 2),
                ("cap_as2l_invalid_paused_flag", |ix| ix.data[5] = 2),
                ("cap_as2l_nonzero_reserved", |ix| ix.data[6] = 1),
            ] {
                let mut ix = good.clone();
                f(&mut ix);
                log.record_neg_multi(name, &mut s, &[&payer, &admin], &[ix], &prot)?;
            }
            // Authority None (immutable program): limits freeze at their last values.
            set(&mut s, sol_master, false, 7, 9)?;
            let frozen = s.get_account(&addr(lim_sol));
            set_programdata_authority(&mut s, None);
            let e = log.record_neg_multi("cap_as2l_authority_none", &mut s, &[&payer, &admin], &[good.clone()], &prot)?;
            ensure!(code(&e, E_REVOKED), "{e}");
            ensure!(s.get_account(&addr(lim_sol)) == frozen);
            log.record_pos("cap_authority_none_limits_frozen", 0);
            // Authority changed: the old authority can no longer set limits.
            set_programdata_authority(&mut s, Some(mallory_pk));
            let e = log.record_neg_multi("cap_as2l_previous_authority", &mut s, &[&payer, &admin], &[good.clone()], &prot)?;
            ensure!(code(&e, E_AUTH), "{e}");
            let cu = send_signed_multi(&mut s, &[&payer, &mallory], &[as2l_ix(sol_master, mallory_pk, false, 0, 0)]).map_err(|e| anyhow!("{e}"))?;
            log.record_pos("cap_as2l_new_authority_ok", cu);
        }
    }
'''
once("    let neg_count = log.rows.iter().filter(|r| r[\"kind\"] == \"negative\").count();",
     SECTION + "\n    let neg_count = log.rows.iter().filter(|r| r[\"kind\"] == \"negative\").count();")
out.write_text(t)
print("wrote", out)
