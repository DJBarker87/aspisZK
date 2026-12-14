//! Signed LiteSVM positive and negative test suite for the width-24 Pool lifecycle
//! instructions (`AS2I` initialize, `AS2D` deposit, `AS2C` checkpoint).
//!
//! Each negative test mutates exactly one condition from a valid signed baseline
//! transaction, asserts rejection, and asserts byte-exact preservation of every
//! protected account (master, lanes, pages, checkpoints, vaults, depositor).
//!
//! Usage: w24_lifecycle_negative <aspis_pool.so> <spl_noop.so> <out.json>

use anyhow::{anyhow, ensure, Result};
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_initialize_w24_instruction,
};
use aspis_pool::*;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, IncrementalMerkleTree24, PairForestCheckpoint24,
    PairForestLaneState24, PairLeafWitness24, ROOT_PAGE_24_ACCOUNT_BYTES,
    ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES,
    ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    encode_digest24_canonical, note_commitment_24, pair_forest_global_root_24, Digest24,
};
use litesvm::LiteSVM;
use sha2::{Digest as _, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::fs;

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const SRC_TOKEN: Pubkey = Pubkey::new_from_array([0x51; 32]);
const EXTRA_KEY: Pubkey = Pubkey::new_from_array([0x52; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);

fn addr(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn sha_hex(b: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(b).into();
    d.iter().map(|x| format!("{x:02x}")).collect()
}

fn meta(k: Pubkey, s: bool, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(addr(k), s)
    } else {
        AccountMeta::new_readonly(addr(k), s)
    }
}

fn mint_data(decimals: u8, initialized: bool) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[36..44].copy_from_slice(&100_000_000u64.to_le_bytes());
    d[44] = decimals;
    d[45] = u8::from(initialized);
    d
}

fn token_acct_data(mint: Pubkey, auth: Pubkey, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(auth.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

fn build_root_page_24(lane_key: Pubkey, page_number: u64, first_seq: u64, roots: &[Digest24]) -> Vec<u8> {
    let mut p = vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES];
    p[..4].copy_from_slice(&ROOT_PAGE_24_MAGIC);
    p[4] = ROOT_PAGE_24_VERSION;
    p[5] = ROOT_PAGE_24_CAPACITY_LOG2;
    p[6] = ROOT_PAGE_24_DIGEST_VER;
    p[8..40].copy_from_slice(lane_key.as_ref());
    p[40..48].copy_from_slice(&page_number.to_le_bytes());
    p[48..56].copy_from_slice(&first_seq.to_le_bytes());
    p[56..58].copy_from_slice(&(roots.len() as u16).to_le_bytes());
    for (i, r) in roots.iter().enumerate() {
        let s = ROOT_PAGE_24_HEADER_BYTES + i * 40;
        p[s..s + 40].copy_from_slice(&encode_digest24_canonical(r));
    }
    p
}

fn make_svm(pool_elf: &[u8], payer: &Keypair) -> Result<LiteSVM> {
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = 1_200_000;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.add_program(addr(POOL), pool_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.set_account(
        payer.pubkey(),
        Account {
            lamports: 100_000_000_000,
            data: vec![],
            owner: addr(SYSTEM),
            executable: false,
            rent_epoch: 0,
        },
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    Ok(s)
}

fn send_signed(s: &mut LiteSVM, payer: &Keypair, ix: Instruction) -> Result<u64, String> {
    let cfg = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(1_200_000)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(
        v1::Message::try_compile_with_config(&payer.pubkey(), &[ix], s.latest_blockhash(), cfg)
            .map_err(|e| format!("{e:?}"))?,
    );
    let tx = VersionedTransaction::try_new(msg, &[payer]).map_err(|e| format!("{e:?}"))?;
    s.send_transaction(tx)
        .map(|r| r.compute_units_consumed)
        .map_err(|e| format!("{e:?}"))
}

fn init_ix(native: bool, payer: Pubkey) -> (Instruction, Pubkey, [Pubkey; 8], Pubkey) {
    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT };
    let token_prog = if native { NATIVE_SOL_TOKEN_PROGRAM_ID } else { LEGACY_SPL_TOKEN_PROGRAM_ID };
    let asset_id = if native { M31(1) } else { M31(77) };
    let (master, _) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
    let lanes: [Pubkey; 8] =
        core::array::from_fn(|i| pool_v1_pair_forest_lane_address(&POOL, &master, i as u8).unwrap().0);
    let vault = if native {
        pool_v1_native_vault_address(&POOL, &master).0
    } else {
        pool_v1_vault_token_account_address(&POOL, &master).0
    };
    let init = PoolInitializationV1 {
        asset_mint: asset_mint.to_bytes(),
        token_program: token_prog.to_bytes(),
        deployment_domain: DOMAIN,
        asset_id,
        verifier_policy: VerifierPolicyV1 {
            registry_program: REGISTRY.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: POLICY,
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
        },
    };
    let data = encode_pair_forest_initialize_w24_instruction(&init).unwrap().to_vec();
    let mut accounts = vec![meta(master, false, true)];
    for l in lanes {
        accounts.push(meta(l, false, true));
    }
    if native {
        accounts.push(meta(vault, false, true));
    } else {
        accounts.push(meta(MINT, false, false));
        accounts.push(meta(vault, false, true));
        accounts.push(meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
    }
    accounts.push(meta(payer, true, true));
    accounts.push(meta(SYSTEM, false, false));
    (Instruction { program_id: addr(POOL), accounts, data }, master, lanes, vault)
}

fn digest(seed: u32) -> Digest24 {
    core::array::from_fn(|i| M31(((seed.wrapping_mul(17).wrapping_add(i as u32 + 3)) % (P - 1)) + 1))
}

struct TestLog {
    rows: Vec<serde_json::Value>,
}
impl TestLog {
    fn new() -> Self {
        Self { rows: Vec::new() }
    }
    fn record_neg(
        &mut self,
        name: &str,
        s: &mut LiteSVM,
        payer: &Keypair,
        ix: Instruction,
        protected: &[Pubkey],
    ) -> Result<()> {
        let before: Vec<_> = protected.iter().map(|k| s.get_account(&addr(*k))).collect();
        let res = send_signed(s, payer, ix);
        ensure!(res.is_err(), "negative test {name} unexpectedly succeeded!");
        let after: Vec<_> = protected.iter().map(|k| s.get_account(&addr(*k))).collect();
        ensure!(before == after, "negative test {name} mutated protected account!");
        let err = res.unwrap_err();
        println!("  PASS neg {name} (rejected, state_unchanged=true)");
        self.rows.push(serde_json::json!({
            "name": name, "kind": "negative", "passed": true, "state_unchanged": true, "error": err
        }));
        Ok(())
    }
    fn record_pos(&mut self, name: &str, cu: u64) {
        println!("  PASS pos {name} (CU={cu})");
        self.rows.push(serde_json::json!({
            "name": name, "kind": "positive", "passed": true, "cu": cu
        }));
    }
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    ensure!(args.len() >= 4, "usage: w24_lifecycle_negative <aspis_pool.so> <spl_noop.so> <out.json>");
    let pool_elf = fs::read(&args[1])?;
    let noop_elf = fs::read(&args[2])?;
    let out_path = &args[3];
    let payer = Keypair::new();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let mut log = TestLog::new();

    // ==================== 1. AS2I INITIALIZE TESTS ====================
    let (base_sol_init, sol_master, sol_lanes, sol_vault) = init_ix(true, payer_pk);
    let (base_spl_init, spl_master, spl_lanes, spl_vault) = init_ix(false, payer_pk);
    let sol_init_prot: Vec<Pubkey> = [sol_master, sol_vault]
        .into_iter()
        .chain(sol_lanes)
        .collect();
    let spl_init_prot: Vec<Pubkey> = [spl_master, spl_vault, MINT]
        .into_iter()
        .chain(spl_lanes)
        .collect();

    // Pos 1: Native SOL AS2I
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let cu = send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        let m = decode_pool_v1_pair_forest_master_v1(&s.get_account(&addr(sol_master)).unwrap().data)
            .map_err(|e| anyhow!("{e:?}"))?;
        ensure!(m.initialized_lane_mask == 0xFF && !m.has_checkpoint && m.next_checkpoint_sequence == 0);
        for i in 0..8 {
            let l = PairForestLaneState24::decode(&s.get_account(&addr(sol_lanes[i])).unwrap().data)
                .map_err(|_| anyhow!("lane decode"))?;
            ensure!(l.lane_id == i as u8 && l.tree.next_leaf_index == 0);
        }
        log.record_pos("as2i_native_ok", cu);
    }

    // Pos 2: SPL AS2I
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(addr(MINT), Account {
            lamports: 10_000_000, data: mint_data(6, true), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
            executable: false, rent_epoch: 0,
        }).unwrap();
        let cu = send_signed(&mut s, &payer, base_spl_init.clone()).map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2i_spl_ok", cu);
    }

    // Pos 3: Native SOL AS2I with prefunded master PDA (anti-griefing)
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(addr(sol_master), Account {
            lamports: 1000, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0,
        }).unwrap();
        let cu = send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2i_native_prefunded_master_ok", cu);
    }

    // Neg AS2I checks (10 checks)
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.data[6] = 16; // wrong digest version
        log.record_neg("as2i_wrong_digest_version", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.data.push(0); // trailing byte
        log.record_neg("as2i_trailing_data", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts.pop(); // short accounts
        log.record_neg("as2i_short_accounts", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts.push(meta(EXTRA_KEY, false, false)); // trailing account
        log.record_neg("as2i_trailing_account", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts[2] = ix.accounts[1].clone(); // duplicate lane account
        log.record_neg("as2i_duplicate_accounts", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts[0] = meta(EXTRA_KEY, false, true); // wrong master PDA
        log.record_neg("as2i_wrong_master_pda", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts[3] = meta(EXTRA_KEY, false, true); // wrong lane PDA
        log.record_neg("as2i_wrong_lane_pda", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts[9] = meta(EXTRA_KEY, false, true); // wrong native vault PDA
        log.record_neg("as2i_wrong_native_vault_pda", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts[11] = meta(EXTRA_KEY, false, false); // wrong system program
        log.record_neg("as2i_wrong_system_program", &mut s, &payer, ix, &sol_init_prot)?;
    }
    {
        // Re-initialize already initialized pool must fail
        let mut s = make_svm(&pool_elf, &payer)?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        log.record_neg("as2i_reinit_rejected", &mut s, &payer, base_sol_init.clone(), &sol_init_prot)?;
    }
    {
        // SPL mint uninitialized
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(addr(MINT), Account {
            lamports: 10_000_000, data: mint_data(6, false), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
            executable: false, rent_epoch: 0,
        }).unwrap();
        log.record_neg("as2i_spl_uninitialized_mint", &mut s, &payer, base_spl_init.clone(), &spl_init_prot)?;
    }
    {
        // SPL mint wrong owner
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(addr(MINT), Account {
            lamports: 10_000_000, data: mint_data(6, true), owner: addr(SYSTEM),
            executable: false, rent_epoch: 0,
        }).unwrap();
        log.record_neg("as2i_spl_mint_wrong_owner", &mut s, &payer, base_spl_init.clone(), &spl_init_prot)?;
    }
    {
        // SPL mint decimals > 13 (overflows u64 base units)
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(addr(MINT), Account {
            lamports: 10_000_000, data: mint_data(14, true), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
            executable: false, rent_epoch: 0,
        }).unwrap();
        log.record_neg("as2i_spl_mint_decimals_overflow", &mut s, &payer, base_spl_init.clone(), &spl_init_prot)?;
    }

    // ==================== 2. AS2D DEPOSIT TESTS ====================
    let owner_k = digest(11);
    let salt_1 = digest(22);
    let salt_2 = digest(33);
    let dep_amount = 50u32;
    let cm_sol = note_commitment_24(&owner_k, dep_amount, M31(1), &salt_1);
    let lane_sol_id = pair_forest_output_lane_24(&cm_sol).unwrap();
    let lane_sol_pk = sol_lanes[usize::from(lane_sol_id)];
    let page0_sol = pool_v1_root_page_address(&POOL, &lane_sol_pk, 0).0;
    let page1_sol = pool_v1_root_page_address(&POOL, &lane_sol_pk, 1).0;
    let dep_sol_data = encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_1, dep_amount)?.to_vec();
    let base_sol_dep = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(sol_master, false, false),
            meta(lane_sol_pk, false, true),
            meta(page0_sol, false, true),
            meta(payer_pk, true, true),
            meta(sol_vault, false, true),
            meta(SYSTEM, false, false),
        ],
        data: dep_sol_data.clone(),
    };
    let sol_dep_prot = [sol_master, lane_sol_pk, page0_sol, page1_sol, sol_vault];

    // Pos 4 & 5: Native SOL Genesis deposit + SamePage deposit
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        let v0 = s.get_account(&addr(sol_vault)).unwrap().lamports;
        let cu1 = send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let v1 = s.get_account(&addr(sol_vault)).unwrap().lamports;
        ensure!(v1 - v0 == u64::from(dep_amount) * 1_000_000, "native deposit delta mismatch");
        let l1 = PairForestLaneState24::decode(&s.get_account(&addr(lane_sol_pk)).unwrap().data).unwrap();
        ensure!(l1.tree.next_leaf_index == 1);
        log.record_pos("as2d_native_genesis_ok", cu1);

        // Second deposit into same lane (find a salt landing in the same lane)
        let mut s2_seed = 100u32;
        let salt_same = loop {
            let cand = digest(s2_seed);
            let cm = note_commitment_24(&owner_k, dep_amount, M31(1), &cand);
            if pair_forest_output_lane_24(&cm).unwrap() == lane_sol_id {
                break cand;
            }
            s2_seed += 1;
        };
        let mut ix2 = base_sol_dep.clone();
        ix2.data = encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_same, dep_amount)?.to_vec();
        let cu2 = send_signed(&mut s, &payer, ix2).map_err(|e| anyhow!("{e}"))?;
        let l2 = PairForestLaneState24::decode(&s.get_account(&addr(lane_sol_pk)).unwrap().data).unwrap();
        ensure!(l2.tree.next_leaf_index == 2);
        log.record_pos("as2d_native_same_page_ok", cu2);
    }

    // Pos 6: Native SOL Rollover deposit (leaf 127 -> 128, page 0 -> page 1)
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        let mut tree = IncrementalMerkleTree24::empty();
        let mut roots = vec![tree.root];
        for i in 0..127u32 {
            let leaf = PairLeafWitness24::single_output(digest(500 + i)).unwrap().leaf_digest();
            tree = tree.append_one(leaf).unwrap().0;
            roots.push(tree.root);
        }
        let lane_bump = pool_v1_pair_forest_lane_address(&POOL, &sol_master, lane_sol_id).unwrap().1;
        let l127 = PairForestLaneState24 { master: sol_master.to_bytes(), lane_id: lane_sol_id, bump: lane_bump, tree };
        s.set_account(addr(lane_sol_pk), Account {
            lamports: 100_000_000, data: l127.encode().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0,
        }).unwrap();
        s.set_account(addr(page0_sol), Account {
            lamports: 100_000_000, data: build_root_page_24(lane_sol_pk, 0, 0, &roots), owner: addr(POOL), executable: false, rent_epoch: 0,
        }).unwrap();
        let roll_ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(sol_master, false, false),
                meta(lane_sol_pk, false, true),
                meta(page0_sol, false, false),
                meta(page1_sol, false, true),
                meta(payer_pk, true, true),
                meta(sol_vault, false, true),
                meta(SYSTEM, false, false),
            ],
            data: dep_sol_data.clone(),
        };
        let cu = send_signed(&mut s, &payer, roll_ix).map_err(|e| anyhow!("{e}"))?;
        let p1 = s.get_account(&addr(page1_sol)).unwrap().data;
        ensure!(u64::from_le_bytes(p1[40..48].try_into().unwrap()) == 1);
        ensure!(u64::from_le_bytes(p1[48..56].try_into().unwrap()) == 128);
        ensure!(u16::from_le_bytes(p1[56..58].try_into().unwrap()) == 1);
        log.record_pos("as2d_native_rollover_ok", cu);
    }

    // Pos 7: SPL Genesis + SamePage deposit
    let cm_spl = note_commitment_24(&owner_k, dep_amount, M31(77), &salt_2);
    let lane_spl_id = pair_forest_output_lane_24(&cm_spl).unwrap();
    let lane_spl_pk = spl_lanes[usize::from(lane_spl_id)];
    let page0_spl = pool_v1_root_page_address(&POOL, &lane_spl_pk, 0).0;
    let dep_spl_data = encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_2, dep_amount)?.to_vec();
    let base_spl_dep = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(spl_master, false, false),
            meta(lane_spl_pk, false, true),
            meta(page0_spl, false, true),
            meta(SRC_TOKEN, false, true),
            meta(MINT, false, false),
            meta(spl_vault, false, true),
            meta(payer_pk, true, false),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            meta(payer_pk, true, true), // note: will fail unique check if same as auth! Use separate depositor or check how AS8D handles payer == auth!
            meta(SYSTEM, false, false),
        ],
        data: dep_spl_data.clone(),
    };
    let _ = base_spl_dep; // handled with distinct depositor key below!

    let dep_auth = Keypair::new();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let spl_dep_genesis_ix = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(spl_master, false, false),
            meta(lane_spl_pk, false, true),
            meta(page0_spl, false, true),
            meta(MINT, false, false),
            meta(SRC_TOKEN, false, true),
            meta(dep_auth_pk, true, false),
            meta(spl_vault, false, true),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            meta(payer_pk, true, true),
            meta(SYSTEM, false, false),
        ],
        data: dep_spl_data.clone(),
    };
    let send_two_signers = |s: &mut LiteSVM, ix: Instruction| -> Result<u64, String> {
        let cfg = v1::TransactionConfig::empty()
            .with_priority_fee(0)
            .with_compute_unit_limit(1_200_000)
            .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
            .with_heap_size(256 * 1024);
        let msg = VersionedMessage::V1(
            v1::Message::try_compile_with_config(&payer.pubkey(), &[ix], s.latest_blockhash(), cfg)
                .map_err(|e| format!("{e:?}"))?,
        );
        let tx = VersionedTransaction::try_new(msg, &[&payer, &dep_auth]).map_err(|e| format!("{e:?}"))?;
        s.send_transaction(tx)
            .map(|r| r.compute_units_consumed)
            .map_err(|e| format!("{e:?}"))
    };
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(addr(MINT), Account {
            lamports: 10_000_000, data: mint_data(6, true), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
            executable: false, rent_epoch: 0,
        }).unwrap();
        send_signed(&mut s, &payer, base_spl_init.clone()).map_err(|e| anyhow!("{e}"))?;
        s.set_account(addr(SRC_TOKEN), Account {
            lamports: 10_000_000, data: token_acct_data(MINT, dep_auth_pk, 1_000_000),
            owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0,
        }).unwrap();
        let cu = send_two_signers(&mut s, spl_dep_genesis_ix.clone()).map_err(|e| anyhow!("{e}"))?;
        let v_amt = u64::from_le_bytes(s.get_account(&addr(spl_vault)).unwrap().data[64..72].try_into().unwrap());
        ensure!(v_amt == u64::from(dep_amount) * 1_000);
        log.record_pos("as2d_spl_genesis_ok", cu);

        // Neg: SPL post-CPI delta mismatch (replace SPL Token program with spl_noop.so)
        let mut s2 = make_svm(&pool_elf, &payer)?;
        s2.set_account(addr(MINT), Account {
            lamports: 10_000_000, data: mint_data(6, true), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
            executable: false, rent_epoch: 0,
        }).unwrap();
        send_signed(&mut s2, &payer, base_spl_init.clone()).map_err(|e| anyhow!("{e}"))?;
        s2.set_account(addr(SRC_TOKEN), Account {
            lamports: 10_000_000, data: token_acct_data(MINT, dep_auth_pk, 1_000_000),
            owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0,
        }).unwrap();
        s2.add_program(addr(LEGACY_SPL_TOKEN_PROGRAM_ID), &noop_elf).map_err(|e| anyhow!("{e:?}"))?;
        let prot = [spl_master, lane_spl_pk, page0_spl, spl_vault, SRC_TOKEN];
        let before: Vec<_> = prot.iter().map(|k| s2.get_account(&addr(*k))).collect();
        let r = send_two_signers(&mut s2, spl_dep_genesis_ix.clone());
        ensure!(r.is_err(), "as2d_spl_post_cpi_delta_mismatch unexpectedly succeeded");
        let after: Vec<_> = prot.iter().map(|k| s2.get_account(&addr(*k))).collect();
        ensure!(before == after, "as2d_spl_post_cpi_delta_mismatch mutated state");
        println!("  PASS neg as2d_spl_post_cpi_delta_mismatch (rejected, state_unchanged=true)");
        log.rows.push(serde_json::json!({
            "name": "as2d_spl_post_cpi_delta_mismatch", "kind": "negative", "passed": true, "state_unchanged": true, "error": r.unwrap_err()
        }));
    }

    // Neg AS2D checks (10 checks)
    let prep_sol_pool = || -> Result<LiteSVM> {
        let mut s = make_svm(&pool_elf, &payer)?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        Ok(s)
    };
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.data[88..92].copy_from_slice(&0u32.to_le_bytes()); // zero amount
        log.record_neg("as2d_zero_amount", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.data[8..12].copy_from_slice(&P.to_le_bytes()); // non-canonical owner_key limb
        log.record_neg("as2d_noncanonical_owner_key", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.data[48..52].copy_from_slice(&P.to_le_bytes()); // non-canonical salt limb
        log.record_neg("as2d_noncanonical_salt", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        let wrong_lane = sol_lanes[usize::from((lane_sol_id + 1) & 7)];
        ix.accounts[1] = meta(wrong_lane, false, true); // wrong lane for commitment
        log.record_neg("as2d_wrong_lane_for_commitment", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.accounts[2] = meta(page1_sol, false, true); // wrong root page PDA (page 1 instead of 0)
        log.record_neg("as2d_wrong_genesis_page_pda", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.accounts[4] = meta(EXTRA_KEY, false, true); // wrong vault
        log.record_neg("as2d_wrong_vault", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.accounts.push(meta(EXTRA_KEY, false, false)); // trailing account
        log.record_neg("as2d_trailing_account", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.accounts.pop(); // short accounts
        log.record_neg("as2d_short_accounts", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        // Corrupted page header on same-page deposit
        let mut s = prep_sol_pool()?;
        send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let mut pdata = s.get_account(&addr(page0_sol)).unwrap().data;
        pdata[56..58].copy_from_slice(&99u16.to_le_bytes()); // corrupt filled_count
        s.set_account(addr(page0_sol), Account {
            lamports: 100_000_000, data: pdata, owner: addr(POOL), executable: false, rent_epoch: 0,
        }).unwrap();
        log.record_neg("as2d_corrupted_page_filled", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        // Rollover missing next_page account
        let mut s = prep_sol_pool()?;
        let mut tree = IncrementalMerkleTree24::empty();
        let mut roots = vec![tree.root];
        for i in 0..127u32 {
            let leaf = PairLeafWitness24::single_output(digest(700 + i)).unwrap().leaf_digest();
            tree = tree.append_one(leaf).unwrap().0;
            roots.push(tree.root);
        }
        let lane_bump = pool_v1_pair_forest_lane_address(&POOL, &sol_master, lane_sol_id).unwrap().1;
        let l127 = PairForestLaneState24 { master: sol_master.to_bytes(), lane_id: lane_sol_id, bump: lane_bump, tree };
        s.set_account(addr(lane_sol_pk), Account {
            lamports: 100_000_000, data: l127.encode().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0,
        }).unwrap();
        s.set_account(addr(page0_sol), Account {
            lamports: 100_000_000, data: build_root_page_24(lane_sol_pk, 0, 0, &roots), owner: addr(POOL), executable: false, rent_epoch: 0,
        }).unwrap();
        log.record_neg("as2d_rollover_missing_next_page", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }

    // ==================== 3. AS2C CHECKPOINT TESTS ====================
    let ckpt0 = pool_v1_pair_forest_checkpoint_address(&POOL, &sol_master, 0).0;
    let ckpt1 = pool_v1_pair_forest_checkpoint_address(&POOL, &sol_master, 1).0;
    let make_ckpt_ix = |ckpt_pk: Pubkey| -> Instruction {
        let mut accs = vec![meta(sol_master, false, true)];
        for l in sol_lanes {
            accs.push(meta(l, false, false));
        }
        accs.push(meta(ckpt_pk, false, true));
        accs.push(meta(payer_pk, true, true));
        accs.push(meta(SYSTEM, false, false));
        Instruction {
            program_id: addr(POOL),
            accounts: accs,
            data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
        }
    };
    let ckpt_prot: Vec<Pubkey> = [sol_master, ckpt0, ckpt1]
        .into_iter()
        .chain(sol_lanes)
        .collect();

    // Pos 8 & 9: Checkpoint 0 (empty) + Deposit + Checkpoint 1 (advanced)
    {
        let mut s = prep_sol_pool()?;
        let cu0 = send_signed(&mut s, &payer, make_ckpt_ix(ckpt0)).map_err(|e| anyhow!("{e}"))?;
        let c0 = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0)).unwrap().data).unwrap();
        ensure!(c0.sequence == 0 && c0.lane_sequences == [0; 8]);
        log.record_pos("as2c_checkpoint_0_ok", cu0);

        // Neg: second checkpoint with zero lane progress must fail
        log.record_neg("as2c_no_progress_rejected", &mut s, &payer, make_ckpt_ix(ckpt1), &ckpt_prot)?;

        // Deposit then checkpoint 1 must succeed and match Poseidon2-24 super-root
        send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        s.expire_blockhash();
        let cu1 = send_signed(&mut s, &payer, make_ckpt_ix(ckpt1)).map_err(|e| anyhow!("{e}"))?;
        let c1 = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt1)).unwrap().data).unwrap();
        let lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
            PairForestLaneState24::decode(&s.get_account(&addr(sol_lanes[i])).unwrap().data)
                .unwrap()
                .tree
                .root
        });
        ensure!(c1.sequence == 1 && c1.global_root == pair_forest_global_root_24(&lane_roots));
        log.record_pos("as2c_checkpoint_1_ok", cu1);
    }

    // Neg AS2C checks (6 more checks)
    {
        let mut s = prep_sol_pool()?;
        let mut ix = make_ckpt_ix(ckpt0);
        ix.data[6] = 16; // wrong digest version
        log.record_neg("as2c_wrong_header", &mut s, &payer, ix, &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = make_ckpt_ix(ckpt0);
        ix.accounts.push(meta(EXTRA_KEY, false, false));
        log.record_neg("as2c_trailing_account", &mut s, &payer, ix, &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = make_ckpt_ix(ckpt0);
        ix.accounts.swap(1, 2); // swapped lane order
        log.record_neg("as2c_swapped_lane_order", &mut s, &payer, ix, &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = make_ckpt_ix(ckpt0);
        ix.accounts[2] = ix.accounts[1].clone(); // duplicate lane
        log.record_neg("as2c_duplicate_lane", &mut s, &payer, ix, &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let ix = make_ckpt_ix(ckpt1); // wrong checkpoint sequence PDA (1 instead of 0)
        log.record_neg("as2c_wrong_checkpoint_pda", &mut s, &payer, ix, &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = make_ckpt_ix(ckpt0);
        ix.accounts[11] = meta(EXTRA_KEY, false, false); // wrong system program
        log.record_neg("as2c_wrong_system_program", &mut s, &payer, ix, &ckpt_prot)?;
    }

    let neg_count = log.rows.iter().filter(|r| r["kind"] == "negative").count();
    let pos_count = log.rows.iter().filter(|r| r["kind"] == "positive").count();
    println!("ALL {}/{} w24 lifecycle tests passed ({neg_count} negative, {pos_count} positive).", log.rows.len(), log.rows.len());
    let summary = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "total": log.rows.len(),
        "negative_passed": neg_count,
        "positive_passed": pos_count,
        "tests": log.rows,
    });
    fs::write(out_path, serde_json::to_string_pretty(&summary)? + "\n")?;
    Ok(())
}
