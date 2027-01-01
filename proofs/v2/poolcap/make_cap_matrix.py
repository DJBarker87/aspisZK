#!/usr/bin/env python3
"""Derive the POOLCAP LiteSVM lifecycle binary from the PIN-6..9 lifecycle matrix.

usage: make_cap_matrix.py SRC/v2_pin6_lifecycle_matrix.rs OUT/v2_poolcap_matrix.rs

The derived binary keeps every step and assertion of the matrix (AS2I, deposits, two
checkpoints, four payments per asset with real proofs and replay rejection) and adds:

* CAP_MODE=fresh: the Pool ELF argument is the POOLCAP build and every AS2D gets the limits
  PDA appended (limits unset), for a like-for-like CU comparison with the PIN-9 run;
* CAP_MODE=upgrade: the Pool ELF argument is the PIN-9 build. After the PIN-9 deposits the
  Pool is upgraded IN PLACE to CAP_ELF through the upgradeable loader (ExtendProgram if needed,
  buffer, Write, Upgrade, signed by the upgrade authority). Then: the old 6/8/10-account deposit
  list is rejected, a substituted limits account is rejected, an unset deposit succeeds, AS2L
  by a non-authority and under authority None is rejected, AS2L creates and updates limits,
  deposits under/at/over the single limit and at/over the total cap, a direct donation to the
  vault (griefing) that fills the cap, and a pause. The checkpoints and all four payments then
  run while deposits are PAUSED and the pool is OVER its cap; after the second checkpoint the
  limits are cleared and a deposit succeeds again.
"""
from pathlib import Path
import sys

src, out = map(Path, sys.argv[1:])
t = src.read_text()


def once(old: str, new: str) -> None:
    global t
    assert t.count(old) == 1, old[:80]
    t = t.replace(old, new)


once("//! End-to-end signed LiteSVM genesis lifecycle + 8-payment matrix for Aspis V2-PIN-6.",
     "//! POOLCAP lifecycle (derived by docs/v2-128/poolcap/make_cap_matrix.py from the V2-PIN-6 matrix).")

HELPERS = r'''
// ============================ POOLCAP helpers ============================
static CAPPED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static SUBST: std::sync::Mutex<Option<Pubkey>> = std::sync::Mutex::new(None);
static CAP_LOG: std::sync::Mutex<Vec<serde_json::Value>> = std::sync::Mutex::new(Vec::new());
const LIMITS_SEED: &[u8] = b"aspis-deposit-limits";
const E_PAUSED: u32 = 0x4153_2040;
const E_ABOVE: u32 = 0x4153_2041;
const E_TOTAL: u32 = 0x4153_2042;
const E_LIMITS_ACCT: u32 = 0x4153_2043;
const E_AUTH: u32 = 0x4153_2044;
const E_REVOKED: u32 = 0x4153_2045;

fn cap_mode() -> String { std::env::var("CAP_MODE").unwrap_or_default() }
fn limits_pda(master: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(&[LIMITS_SEED, master.as_ref()], &POOL).0
}
fn programdata_key() -> Pubkey {
    Pubkey::find_program_address(&[POOL.as_ref()], &solana_program::bpf_loader_upgradeable::id()).0
}
fn admin() -> &'static Keypair {
    static KEY: std::sync::OnceLock<Keypair> = std::sync::OnceLock::new();
    KEY.get_or_init(|| solana_keypair::Keypair::new_from_array([93; 32]))
}
fn admin_pk() -> Pubkey { Pubkey::new_from_array(admin().pubkey().to_bytes()) }
fn cap_record(v: serde_json::Value) {
    println!("  POOLCAP {v}");
    CAP_LOG.lock().unwrap().push(v);
}
fn cap_fix(ixs: &[Instruction]) -> Vec<Instruction> {
    ixs.iter().map(|ix| {
        let mut ix = ix.clone();
        if CAPPED.load(std::sync::atomic::Ordering::Relaxed)
            && ix.program_id == addr(POOL) && ix.data.len() >= 4 && &ix.data[..4] == b"AS2D"
        {
            let master = Pubkey::new_from_array(ix.accounts[0].pubkey.to_bytes());
            let k = SUBST.lock().unwrap().unwrap_or_else(|| limits_pda(&master));
            ix.accounts.push(meta(k, false, false));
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
fn expect_custom(name: &str, r: Result<(u64, usize, Vec<u8>)>, code: u32) -> Result<()> {
    let err = match r { Ok(_) => return Err(anyhow!("{name}: unexpectedly succeeded")), Err(e) => e.to_string() };
    ensure!(err.contains(&format!("Custom({code})")), "{name}: expected Custom({code:#x}), got {err}");
    cap_record(serde_json::json!({"name": name, "kind": "negative", "code": format!("{code:#x}")}));
    Ok(())
}
fn loader_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id: addr(Pubkey::new_from_array(solana_program::bpf_loader_upgradeable::id().to_bytes())), accounts, data }
}
/// In-place upgrade of POOL to `elf` through the upgradeable loader, signed by `admin()`.
fn upgrade_pool(s: &mut LiteSVM, elf: &[u8]) -> Result<()> {
    let pd = programdata_key();
    let old_len = s.get_account(&addr(pd)).unwrap().data.len() - 45;
    let auth = admin_pk();
    let payer = sim_payer();
    // The loader refuses a second extension or upgrade in the slot of the last deployment.
    let clock = Pubkey::new_from_array(solana_program::sysvar::clock::id().to_bytes());
    let slot0 = u64::from_le_bytes(s.get_account(&addr(clock)).unwrap().data[0..8].try_into().unwrap());
    s.warp_to_slot(slot0 + 1);
    if elf.len() > old_len {
        let extra = (elf.len() - old_len) as u32;
        // ExtendProgram (tag 6): programdata, program, system program, payer.
        let mut d = vec![6u8, 0, 0, 0];
        d.extend_from_slice(&extra.to_le_bytes());
        let ix = loader_ix(d, vec![meta(pd, false, true), meta(POOL, false, true),
                                   meta(SYSTEM, false, false), meta(payer, true, true)]);
        s.expire_blockhash();
        send_signed_tx(s, &[ix], &[signer()], STRICT_LIMIT).map_err(|e| anyhow!("extend: {e}"))?;
        // ExtendProgram redeploys; the upgrade must land in a later slot.
        s.warp_to_slot(slot0 + 2);
    }
    let buffer = Keypair::new_from_array([94; 32]);
    let buf_pk = Pubkey::new_from_array(buffer.pubkey().to_bytes());
    let space = 37 + elf.len();
    let lamports = s.minimum_balance_for_rent_exemption(space);
    let mut create = vec![0u8, 0, 0, 0];
    create.extend_from_slice(&lamports.to_le_bytes());
    create.extend_from_slice(&(space as u64).to_le_bytes());
    create.extend_from_slice(&solana_program::bpf_loader_upgradeable::id().to_bytes());
    let create_ix = Instruction { program_id: addr(SYSTEM), accounts: vec![meta(payer, true, true), meta(buf_pk, true, true)], data: create };
    let init_ix = loader_ix(vec![0, 0, 0, 0], vec![meta(buf_pk, false, true), meta(auth, false, false)]);
    s.expire_blockhash();
    send_signed_tx(s, &[create_ix, init_ix], &[signer(), &buffer], STRICT_LIMIT).map_err(|e| anyhow!("buffer: {e}"))?;
    for (i, chunk) in elf.chunks(800).enumerate() {
        let mut d = vec![1u8, 0, 0, 0];
        d.extend_from_slice(&((i * 800) as u32).to_le_bytes());
        d.extend_from_slice(&(chunk.len() as u64).to_le_bytes());
        d.extend_from_slice(chunk);
        let ix = loader_ix(d, vec![meta(buf_pk, false, true), meta(auth, true, false)]);
        send_signed_tx(s, &[ix], &[signer(), admin()], STRICT_LIMIT).map_err(|e| anyhow!("write {i}: {e}"))?;
    }
    let rent = Pubkey::new_from_array(solana_program::sysvar::rent::id().to_bytes());
    let clock = Pubkey::new_from_array(solana_program::sysvar::clock::id().to_bytes());
    let up = loader_ix(vec![3, 0, 0, 0], vec![meta(pd, false, true), meta(POOL, false, true), meta(buf_pk, false, true),
        meta(payer, false, true), meta(rent, false, false), meta(clock, false, false), meta(auth, true, false)]);
    s.expire_blockhash();
    send_signed_tx(s, &[up], &[signer(), admin()], STRICT_LIMIT).map_err(|e| anyhow!("upgrade: {e}"))?;
    let slot = u64::from_le_bytes(s.get_account(&addr(clock)).unwrap().data[0..8].try_into().unwrap());
    s.warp_to_slot(slot + 1);
    let pd_after = s.get_account(&addr(pd)).unwrap();
    ensure!(&pd_after.data[45..45 + elf.len()] == elf, "programdata does not hold the new ELF");
    Ok(())
}
'''
once("fn send_signed_tx(", HELPERS + "\nfn send_signed_tx(")
once("""    cu_limit: u32,
) -> Result<(u64, usize, Vec<u8>)> {
    let config""", """    cu_limit: u32,
) -> Result<(u64, usize, Vec<u8>)> {
    let fixed = cap_fix(ixs);
    let ixs = &fixed[..];
    let config""")

UPGRADE = r'''    // ==================== POOLCAP: in-place upgrade and deposit limits ====================
    let mut spendable = |s: &LiteSVM| token_balance(s, vault_key, native) - vault_rent_initial;
    if cap_mode() == "upgrade" {
        let cap_elf = fs::read(std::env::var("CAP_ELF")?)?;
        put(&mut s, admin_pk(), SYSTEM, 10_000_000_000, vec![])?;
        set_programdata_authority(&mut s, Some(admin_pk()));
        upgrade_pool(&mut s, &cap_elf)?;
        cap_record(serde_json::json!({"name": format!("{asset_label}_upgrade_pin9_to_poolcap"), "kind": "positive"}));
        let n = rng.digest24();
        // old (PIN-9) account list on the upgraded program: rejected
        let r = do_deposit(&mut s, &mut lane_leaves, n, 7, 1, "x");
        ensure!(r.is_err(), "{asset_label}: old deposit list accepted after upgrade");
        cap_record(serde_json::json!({"name": format!("{asset_label}_old_list_rejected"), "kind": "negative", "error": r.err().unwrap().to_string()}));
        CAPPED.store(true, std::sync::atomic::Ordering::Relaxed);
        for (tag, sub) in [("system_key", Pubkey::new_from_array([0x61; 32])), ("vault", vault_key), ("other_master_pda", limits_pda(&Pubkey::new_from_array([0x62; 32])))] {
            *SUBST.lock().unwrap() = Some(sub);
            let r = do_deposit(&mut s, &mut lane_leaves, n, 7, 1, "x").map(|_| (0, 0, vec![]));
            *SUBST.lock().unwrap() = None;
            expect_custom(&format!("{asset_label}_substituted_limits_{tag}"), r, E_LIMITS_ACCT)?;
        }
        do_deposit(&mut s, &mut lane_leaves, n, 7, 1, &format!("{asset_label}_deposit_after_upgrade_unset"))?;
        cap_record(serde_json::json!({"name": format!("{asset_label}_deposit_after_upgrade_unset"), "kind": "positive"}));
        // AS2L authority checks
        let mallory = Keypair::new_from_array([95; 32]);
        let mallory_pk = Pubkey::new_from_array(mallory.pubkey().to_bytes());
        put(&mut s, mallory_pk, SYSTEM, 1_000_000_000, vec![])?;
        s.expire_blockhash();
        let r = send_signed_tx(&mut s, &[as2l_ix(master_key, mallory_pk, true, 0, 0)], &[signer(), &mallory], STRICT_LIMIT);
        expect_custom(&format!("{asset_label}_as2l_non_authority"), r, E_AUTH)?;
        let mut wrong_pd = as2l_ix(master_key, admin_pk(), true, 0, 0);
        wrong_pd.accounts[3] = meta(Pubkey::find_program_address(&[VERIFIER.as_ref()], &solana_program::bpf_loader_upgradeable::id()).0, false, false);
        s.expire_blockhash();
        let r = send_signed_tx(&mut s, &[wrong_pd], &[signer(), admin()], STRICT_LIMIT);
        expect_custom(&format!("{asset_label}_as2l_other_programdata"), r, E_AUTH)?;
        set_programdata_authority(&mut s, None);
        s.expire_blockhash();
        let r = send_signed_tx(&mut s, &[as2l_ix(master_key, admin_pk(), true, 0, 0)], &[signer(), admin()], STRICT_LIMIT);
        expect_custom(&format!("{asset_label}_as2l_authority_none"), r, E_REVOKED)?;
        ensure!(s.get_account(&addr(limits_pda(&master_key))).map(|a| a.data.is_empty()).unwrap_or(true));
        set_programdata_authority(&mut s, Some(admin_pk()));
        // create limits: single deposit <= 5 units, no total
        s.expire_blockhash();
        let (cu, _, _) = send_signed_tx(&mut s, &[as2l_ix(master_key, admin_pk(), false, 5 * unit, 0)], &[signer(), admin()], STRICT_LIMIT)?;
        cap_record(serde_json::json!({"name": format!("{asset_label}_as2l_create"), "kind": "positive", "cu": cu}));
        for (amt, ok) in [(4u32, true), (5, true), (6, false)] {
            let r = do_deposit(&mut s, &mut lane_leaves, rng.digest24(), 7, amt, &format!("{asset_label}_deposit_single_{amt}"));
            if ok { r?; cap_record(serde_json::json!({"name": format!("{asset_label}_deposit_single_limit_{amt}_of_5"), "kind": "positive"})); }
            else { expect_custom(&format!("{asset_label}_deposit_single_limit_{amt}_of_5"), r.map(|_| (0, 0, vec![])), E_ABOVE)?; }
        }
        // total cap: current spendable + 3 units
        let cap = spendable(&s) + 3 * unit;
        s.expire_blockhash();
        let (cu, _, _) = send_signed_tx(&mut s, &[as2l_ix(master_key, admin_pk(), false, 0, cap)], &[signer(), admin()], STRICT_LIMIT)?;
        cap_record(serde_json::json!({"name": format!("{asset_label}_as2l_update"), "kind": "positive", "cu": cu}));
        let r = do_deposit(&mut s, &mut lane_leaves, rng.digest24(), 7, 4, "x");
        expect_custom(&format!("{asset_label}_deposit_total_over_by_1"), r.map(|_| (0, 0, vec![])), E_TOTAL)?;
        do_deposit(&mut s, &mut lane_leaves, rng.digest24(), 7, 3, &format!("{asset_label}_deposit_total_at_cap"))?;
        ensure!(spendable(&s) == cap);
        cap_record(serde_json::json!({"name": format!("{asset_label}_deposit_total_at_cap"), "kind": "positive"}));
        let r = do_deposit(&mut s, &mut lane_leaves, rng.digest24(), 7, 1, "x");
        expect_custom(&format!("{asset_label}_deposit_total_full"), r.map(|_| (0, 0, vec![])), E_TOTAL)?;
        // griefing: raise the cap by 10 units, then someone donates 10 units straight to the vault
        s.expire_blockhash();
        send_signed_tx(&mut s, &[as2l_ix(master_key, admin_pk(), false, 0, cap + 10 * unit)], &[signer(), admin()], STRICT_LIMIT)?;
        if native {
            let mut d = vec![2u8, 0, 0, 0];
            d.extend_from_slice(&(10 * unit).to_le_bytes());
            let ix = Instruction { program_id: addr(SYSTEM), accounts: vec![meta(payer_pk, true, true), meta(vault_key, false, true)], data: d };
            s.expire_blockhash();
            send_signed_tx(&mut s, &[ix], &[signer()], STRICT_LIMIT)?;
        } else {
            let mut a = s.get_account(&addr(vault_key)).unwrap();
            let amt = u64::from_le_bytes(a.data[64..72].try_into().unwrap()) + 10 * unit;
            a.data[64..72].copy_from_slice(&amt.to_le_bytes());
            s.set_account(addr(vault_key), a).unwrap();
        }
        let r = do_deposit(&mut s, &mut lane_leaves, rng.digest24(), 7, 1, "x");
        expect_custom(&format!("{asset_label}_deposit_after_vault_donation"), r.map(|_| (0, 0, vec![])), E_TOTAL)?;
        total_donated += 10 * unit;
        // pause, and leave the pool over its cap for every spend that follows
        s.expire_blockhash();
        send_signed_tx(&mut s, &[as2l_ix(master_key, admin_pk(), true, 1, 1)], &[signer(), admin()], STRICT_LIMIT)?;
        let r = do_deposit(&mut s, &mut lane_leaves, rng.digest24(), 7, 1, "x");
        expect_custom(&format!("{asset_label}_deposit_paused"), r.map(|_| (0, 0, vec![])), E_PAUSED)?;
        cap_record(serde_json::json!({"name": format!("{asset_label}_paused_and_over_cap_before_spends"), "kind": "state", "spendable": spendable(&s), "max_total": 1}));
    }
'''
once("    let expected_vault_after_deps = vault_rent_initial + total_deposited_units * unit;",
     UPGRADE + "    let expected_vault_after_deps = vault_rent_initial + total_deposited_units * unit + total_donated;")
once("    let mut total_deposited_units: u64 = 0;\n",
     "    let mut total_deposited_units: u64 = 0;\n    let mut total_donated: u64 = 0;\n")

TAIL = r'''    if cap_mode() == "upgrade" {
        // spends and checkpoints above ran while paused and over the cap; now clear the limits
        s.expire_blockhash();
        send_signed_tx(&mut s, &[as2l_ix(master_key, admin_pk(), false, 0, 0)], &[signer(), admin()], STRICT_LIMIT)?;
        let lane_pk = lanes[7];
        let lane = PairForestLaneState24::decode(&s.get_account(&addr(lane_pk)).unwrap().data).map_err(|_| anyhow!("lane"))?;
        let idx = lane.tree.next_leaf_index;
        let page = pool_v1_root_page_address(&POOL, &lane_pk, 0).0;
        let owner = pin8_owner(&rng.digest24());
        let data = encode_pair_forest_deposit_w24_instruction(&owner, 2, 7, idx)?.to_vec();
        let (accs, signers_v): (Vec<AccountMeta>, Vec<&Keypair>) = if native {
            (vec![meta(master_key, false, false), meta(lane_pk, false, true), meta(page, false, true),
                  meta(payer_pk, true, true), meta(vault_key, false, true), meta(SYSTEM, false, false)], vec![signer()])
        } else {
            (vec![meta(master_key, false, false), meta(lane_pk, false, true), meta(page, false, true), meta(mint(), false, false),
                  meta(SRC_TOKEN, false, true), meta(dep_auth_pk, true, false), meta(vault_key, false, true),
                  meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false)], vec![signer(), &dep_auth])
        };
        s.expire_blockhash();
        let (cu, _, _) = send_signed_tx(&mut s, &[Instruction { program_id: addr(POOL), accounts: accs, data }], &signers_v, STRICT_LIMIT)?;
        cap_record(serde_json::json!({"name": format!("{asset_label}_deposit_after_limits_cleared"), "kind": "positive", "cu": cu}));
        CAPPED.store(false, std::sync::atomic::Ordering::Relaxed);
    }
    Ok(PoolRunOutput {
        init_cu,
        deposit_cus,'''
once("""    Ok(PoolRunOutput {
        init_cu,
        deposit_cus,
        ckpt0_cu,
        ckpt1_cu,
        payment_cases,
    })
}""", TAIL + """
        ckpt0_cu,
        ckpt1_cu,
        payment_cases,
    })
}""")
once('        "cases": all_cases\n', '        "cases": all_cases,\n        "cap_mode": cap_mode(),\n        "poolcap": *CAP_LOG.lock().unwrap()\n')
once('let summary = serde_json::json!({', 'let summary = serde_json::json!({\n        "cap_elf_sha256": std::env::var("CAP_ELF").ok().map(|p| sha_hex(&fs::read(p).unwrap())),')
once("""    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();""",
"""    ensure!(!cfg!(debug_assertions), "release build required");
    if cap_mode() == "fresh" {
        CAPPED.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    let args: Vec<String> = std::env::args().collect();""")
out.write_text(t)
print("wrote", out)
