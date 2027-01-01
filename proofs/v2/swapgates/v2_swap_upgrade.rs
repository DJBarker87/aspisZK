//! In-place upgrade rehearsal from the pinned V2-PIN-9 Pool ELF (6e7e3627) to the
//! solmath-fields swap Pool ELF (73ee0cbe) under signed LiteSVM for both native SOL
//! and legacy SPL pools.
//!
//! Two parallel LiteSVM instances run the exact same sequence of signed transactions:
//! - `ctrl`: remains on the PIN-9 Pool ELF throughout Phase 1 and Phase 2.
//! - `upg`: runs Phase 1 on the PIN-9 Pool ELF, executes a signed BPFLoaderUpgradeable
//!   `ExtendProgram` (+5,696 B) and `Upgrade` transaction to replace the Pool program
//!   in place with the swap ELF (73ee0cbe) while preserving all Pool state accounts,
//!   and then runs Phase 2 on the upgraded swap Pool ELF.
//!
//! After every transaction in Phase 1 and Phase 2, every Pool account (master, all 8
//! lanes, all created root pages, all checkpoints, all nullifier markers, vault,
//! destination, and fee payout) is compared byte-for-byte between `ctrl` and `upg`.
//!
//! Usage: v2_swap_upgrade <pin9_pool.so> <swap_pool.so> <verifier.so> <noop.so> <out.json> [cache_dir]

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_initialize_w24_instruction,
    pool_v1_pair_forest_nullifier_marker_24_address,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    expiry_slot_after_24, pair_forest_output_lane_24, OutputNoteWitness24, PairForestCheckpoint24,
    PairForestLaneState24, PairForestTerminalRequest24, PairInputNoteWitness24, PairLeafWitness24,
    PairLiveSnapshot24, PrivateTransferPublic24, WithdrawalPublic24,
    DEFAULT_EXPIRY_WINDOW_SLOTS_24,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_auth_key_24, derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24,
    encode_digest24_canonical, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, split_owner, Digest24, PAIR_EMPTY_ROOTS_24,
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
use std::path::Path;

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const MINT_241: Pubkey = Pubkey::new_from_array([
    0x72, 0xfa, 0x00, 0x00, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
    0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const SRC_TOKEN: Pubkey = Pubkey::new_from_array([0x51; 32]);
const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
const BUFFER_KEY: Pubkey = Pubkey::new_from_array([0x77; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const STRICT_LIMIT: u32 = 1_299_999;

const PROFILE: [u8; 32] = [
    0xac, 0x15, 0x44, 0xc2, 0xba, 0x5e, 0x98, 0x3b, 0x8b, 0x99, 0x3f, 0x7e, 0x57, 0xb6, 0x2d, 0x09,
    0xf1, 0x27, 0x2d, 0x55, 0x6a, 0x2b, 0xd2, 0x93, 0x54, 0x66, 0x49, 0xc5, 0xa7, 0x6c, 0x8a, 0x6f,
];
const RELEASE: [u8; 32] = [
    0x9b, 0x22, 0xe0, 0xff, 0x66, 0x40, 0xd8, 0x78, 0x85, 0xa7, 0x1f, 0x93, 0x9e, 0xaa, 0x5e, 0xc0,
    0x42, 0x3a, 0x3d, 0x38, 0x9f, 0x8f, 0x8e, 0x51, 0x4a, 0xb8, 0xd5, 0x9c, 0xed, 0x62, 0xb6, 0xf7,
];
const SK: [M31; 10] = [
    M31(958301060),
    M31(1227920729),
    M31(1528314896),
    M31(574979679),
    M31(1635473808),
    M31(1176158893),
    M31(948850427),
    M31(900180982),
    M31(1903647589),
    M31(1258665564),
];

fn pin8_owner(nk: &Digest24) -> Digest24 {
    split_owner(&derive_auth_key_24(&SK), nk)
}

fn addr(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn sha_hex(b: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(b).into();
    d.iter().map(|x| format!("{x:02x}")).collect()
}

fn sha_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices {
        h.update(s);
    }
    h.finalize().into()
}

fn meta(k: Pubkey, s: bool, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(addr(k), s)
    } else {
        AccountMeta::new_readonly(addr(k), s)
    }
}

fn payer_kp() -> Keypair {
    Keypair::new_from_array([91; 32])
}

fn dep_auth_kp() -> Keypair {
    Keypair::new_from_array([92; 32])
}

fn upgrade_auth_kp() -> Keypair {
    Keypair::new_from_array([93; 32])
}

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }
    fn m31(&mut self) -> M31 {
        M31(((self.u64() >> 33) as u32) % P)
    }
    fn digest24(&mut self) -> Digest24 {
        let mut d: Digest24 = core::array::from_fn(|_| self.m31());
        if d[9] == M31::ZERO {
            d[9] = M31::ONE;
        }
        d
    }
}

fn make_carrier_payload(withdrawal: bool) -> (Vec<u8>, [u8; 32]) {
    let mut data = vec![0x33u8; 400];
    data[..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
    data[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
    data[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = if withdrawal { 2 } else { 1 };
    data[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 1;
    let digest = sha_slices(&[
        POOL_V1_DELIVERY_DIGEST_DOMAIN,
        &data[POOL_V2_DELIVERY_RANGE_START..],
    ]);
    (data, digest)
}

fn mint_data(decimals: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[36..44].copy_from_slice(&100_000_000_000u64.to_le_bytes());
    d[44] = decimals;
    d[45] = 1;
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

fn put(s: &mut LiteSVM, k: Pubkey, owner: Pubkey, lamports: u64, data: Vec<u8>) -> Result<()> {
    s.set_account(
        addr(k),
        Account {
            lamports,
            data,
            owner: addr(owner),
            executable: false,
            rent_epoch: 0,
        },
    )
    .map_err(|e| anyhow!("{e:?}"))
}

fn send_signed_tx(
    s: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair],
    cu_limit: u32,
) -> Result<(u64, Vec<u8>)> {
    s.expire_blockhash();
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(cu_limit)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(v1::Message::try_compile_with_config(
        &signers[0].pubkey(),
        ixs,
        s.latest_blockhash(),
        config,
    )?);
    let tx = VersionedTransaction::try_new(msg, signers)?;
    let res = s
        .send_transaction(tx)
        .map_err(|e| anyhow!("tx failed: {e:?}"))?;
    Ok((res.compute_units_consumed, res.return_data.data))
}

fn compute_lane_merkle_siblings(
    leaves: &[Digest24],
    leaf_index: usize,
    expected_root: Digest24,
) -> Result<[Digest24; 20]> {
    ensure!(leaf_index < leaves.len(), "leaf index out of bounds");
    let mut sibs = [PAIR_EMPTY_ROOTS_24[0]; 20];
    let mut cur: Vec<Digest24> = leaves.to_vec();
    let mut idx = leaf_index;
    for level in 0..20 {
        let sib_idx = idx ^ 1;
        sibs[level] = if sib_idx < cur.len() {
            cur[sib_idx]
        } else {
            PAIR_EMPTY_ROOTS_24[level]
        };
        let parent_count = (cur.len() + 1) / 2;
        let mut next = Vec::with_capacity(parent_count);
        for p in 0..parent_count {
            let left = cur[2 * p];
            let right = if 2 * p + 1 < cur.len() {
                cur[2 * p + 1]
            } else {
                PAIR_EMPTY_ROOTS_24[level]
            };
            next.push(merkle_node_compress_24(&left, &right));
        }
        cur = next;
        idx >>= 1;
    }
    ensure!(cur.len() == 1 && cur[0] == expected_root, "lane root mismatch");
    Ok(sibs)
}

fn compute_super_root_siblings(lane_roots: &[Digest24; 8], lane: usize) -> [Digest24; 3] {
    let s0 = lane_roots[lane ^ 1];
    let l1: [Digest24; 4] = core::array::from_fn(|i| {
        merkle_node_compress_24(&lane_roots[2 * i], &lane_roots[2 * i + 1])
    });
    let s1 = l1[(lane >> 1) ^ 1];
    let l2: [Digest24; 2] = core::array::from_fn(|i| {
        merkle_node_compress_24(&l1[2 * i], &l1[2 * i + 1])
    });
    let s2 = l2[(lane >> 2) ^ 1];
    [s0, s1, s2]
}

#[derive(Clone)]
struct NoteRecord {
    nk: Digest24,
    salt: Digest24,
    value: u32,
    pair_leaf: PairLeafWitness24,
    selected_second: bool,
    lane: u8,
    leaf_index: u64,
}

fn assert_accounts_equal(
    step: &str,
    ctrl: &LiteSVM,
    upg: &LiteSVM,
    keys: &[(&str, Pubkey)],
) -> Result<()> {
    for (label, k) in keys {
        let a = ctrl.get_account(&addr(*k));
        let b = upg.get_account(&addr(*k));
        match (a, b) {
            (None, None) => {}
            (Some(aa), Some(bb)) => {
                ensure!(
                    aa.owner == bb.owner
                        && aa.lamports == bb.lamports
                        && aa.executable == bb.executable
                        && aa.data == bb.data,
                    "step {step}: account {label} ({k}) diverged between PIN-9 control and upgraded swap Pool"
                );
            }
            _ => {
                return Err(anyhow!(
                    "step {step}: account {label} ({k}) presence mismatch between control and upgraded Pool"
                ));
            }
        }
    }
    Ok(())
}

fn init_svm(
    pin9_pool: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
    native: bool,
    master_key: Pubkey,
    upgrade_auth_pk: Pubkey,
) -> Result<(LiteSVM, Pubkey, Pubkey)> {
    let payer = payer_kp();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let dep_auth = dep_auth_kp();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let unit: u64 = if native { 1_000_000 } else { 1_000 };

    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = STRICT_LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);

    s.add_program(
        addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        noop_elf,
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(POOL), pin9_pool)
        .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(VERIFIER), verifier_elf)
        .map_err(|e| anyhow!("{e:?}"))?;

    // Set upgrade_authority_address = Some(upgrade_auth_pk) on POOL's ProgramData account
    // so the subsequent BPFLoaderUpgradeable ExtendProgram + Upgrade transactions are signed and verified.
    let loader = solana_program::bpf_loader_upgradeable::id();
    let (pool_pd, _) = Pubkey::find_program_address(&[POOL.as_ref()], &loader);
    let mut pd_acct = s
        .get_account(&addr(pool_pd))
        .ok_or_else(|| anyhow!("missing POOL programdata"))?;
    ensure!(pd_acct.data.len() == 45 + pin9_pool.len(), "unexpected programdata len");
    pd_acct.data[12] = 1; // Option::Some
    pd_acct.data[13..45].copy_from_slice(upgrade_auth_pk.as_ref());
    s.set_account(addr(pool_pd), pd_acct)
        .map_err(|e| anyhow!("{e:?}"))?;

    put(&mut s, payer_pk, SYSTEM, 500_000_000_000, vec![])?;
    put(&mut s, upgrade_auth_pk, SYSTEM, 10_000_000_000, vec![])?;

    let (reg_key, reg_bump) =
        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &master_key);
    let (ent_key, ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
        &REGISTRY,
        &master_key,
        &PROFILE,
        &RELEASE,
    );
    let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
    let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);
    let reg_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
        bump: reg_bump,
        programdata_bump: reg_pd_bump,
        flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
        pool: master_key.to_bytes(),
        authority: [0; 32],
        policy_binding: POLICY,
        generation: 1,
        minimum_activation_delay_slots: 1,
        registry_program: REGISTRY.to_bytes(),
        loader_program: loader.to_bytes(),
        programdata_address: reg_pd.to_bytes(),
        executable_hash: [0xa5; 32],
    })
    .map_err(|e| anyhow!("{e:?}"))?;
    let ent_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
        bump: ent_bump,
        programdata_bump: ver_pd_bump,
        status: VerifierEntryStatusV1::Active,
        statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        pool: master_key.to_bytes(),
        verifier_program: VERIFIER.to_bytes(),
        profile_binding: PROFILE,
        release_binding: RELEASE,
        loader_program: loader.to_bytes(),
        programdata_address: ver_pd.to_bytes(),
        executable_hash: [0x5a; 32],
        expected_upgrade_authority: [0; 32],
        activation_slot: 0,
        retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
        policy_binding: POLICY,
    })
    .map_err(|e| anyhow!("{e:?}"))?;

    put(&mut s, reg_key, REGISTRY, 10_000_000, reg_bytes.to_vec())?;
    put(&mut s, ent_key, REGISTRY, 10_000_000, ent_bytes.to_vec())?;
    put(&mut s, VCHECK, VERIFIER, 50_000_000, vec![0u8; 1768])?;

    if native {
        put(&mut s, PAYOUT, SYSTEM, 10_000_000, vec![])?;
        put(&mut s, DEST, SYSTEM, 10_000_000, vec![])?;
    } else {
        put(&mut s, MINT_241, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6))?;
        put(
            &mut s,
            SRC_TOKEN,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT_241, dep_auth_pk, 100_000 * unit),
        )?;
        put(
            &mut s,
            PAYOUT,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT_241, payer_pk, 17 * unit),
        )?;
        put(
            &mut s,
            DEST,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT_241, payer_pk, 23 * unit),
        )?;
    }

    Ok((s, reg_key, ent_key))
}

fn perform_inplace_upgrade(
    upg: &mut LiteSVM,
    swap_pool: &[u8],
    pin9_len: usize,
) -> Result<(u64, u64, usize)> {
    let loader = solana_program::bpf_loader_upgradeable::id();
    let (pool_pd, _) = Pubkey::find_program_address(&[POOL.as_ref()], &loader);
    let payer = payer_kp();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let upg_auth = upgrade_auth_kp();
    let upg_auth_pk = Pubkey::new_from_array(upg_auth.pubkey().to_bytes());

    let raw_delta = swap_pool.len().saturating_sub(pin9_len);
    // Solana's BPFLoaderUpgradeable::ExtendProgram requires >= 10,240 bytes per extend.
    let additional_bytes = if raw_delta > 0 { raw_delta.max(10_240) } else { 0 };
    let extend_cu = if additional_bytes > 0 {
        let mut extend_data = Vec::with_capacity(8);
        extend_data.extend_from_slice(&6u32.to_le_bytes()); // ExtendProgram
        extend_data.extend_from_slice(&(additional_bytes as u32).to_le_bytes());
        let extend_ix = Instruction {
            program_id: addr(loader),
            accounts: vec![
                meta(pool_pd, false, true),
                meta(POOL, false, true),
                meta(SYSTEM, false, false),
                meta(payer_pk, true, true),
            ],
            data: extend_data,
        };
        send_signed_tx(upg, &[extend_ix], &[&payer], STRICT_LIMIT)?.0
    } else {
        0
    };
    upg.warp_to_slot(152);

    // Stage buffer account holding UpgradeableLoaderState::Buffer { authority_address: Some(upg_auth_pk) } + swap_pool
    let buf_len = 37 + swap_pool.len();
    let mut buf_data = Vec::with_capacity(buf_len);
    buf_data.extend_from_slice(&1u32.to_le_bytes()); // Buffer
    buf_data.push(1u8); // Option::Some
    buf_data.extend_from_slice(upg_auth_pk.as_ref());
    buf_data.extend_from_slice(swap_pool);
    let buf_rent = upg.minimum_balance_for_rent_exemption(buf_len);
    put(upg, BUFFER_KEY, loader, buf_rent, buf_data)?;

    // Execute signed UpgradeableLoaderInstruction::Upgrade
    let upgrade_ix = Instruction {
        program_id: addr(loader),
        accounts: vec![
            meta(pool_pd, false, true),
            meta(POOL, false, true),
            meta(BUFFER_KEY, false, true),
            meta(payer_pk, false, true), // spill account
            meta(solana_program::sysvar::rent::ID, false, false),
            meta(solana_program::sysvar::clock::ID, false, false),
            meta(upg_auth_pk, true, false),
        ],
        data: 3u32.to_le_bytes().to_vec(), // Upgrade
    };
    let (upgrade_cu, _) = send_signed_tx(upg, &[upgrade_ix], &[&payer, &upg_auth], STRICT_LIMIT)?;

    // Verify ProgramData bytes now match swap_pool exactly
    let pd_after = upg
        .get_account(&addr(pool_pd))
        .ok_or_else(|| anyhow!("missing programdata after upgrade"))?;
    ensure!(
        pd_after.data.len() >= 45 + swap_pool.len()
            && &pd_after.data[45..45 + swap_pool.len()] == swap_pool,
        "ProgramData bytes do not match swap ELF after Upgrade"
    );
    Ok((extend_cu, upgrade_cu, additional_bytes))
}

fn run_rehearsal(
    pin9_pool: &[u8],
    swap_pool: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
    cache_dir: &Path,
    native: bool,
    seed: u64,
) -> Result<serde_json::Value> {
    let asset = if native { "SOL" } else { "SPL" };
    let mut rng = Rng(seed);
    let payer = payer_kp();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let dep_auth = dep_auth_kp();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let upg_auth = upgrade_auth_kp();
    let upg_auth_pk = Pubkey::new_from_array(upg_auth.pubkey().to_bytes());

    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT_241 };
    let token_prog = if native {
        NATIVE_SOL_TOKEN_PROGRAM_ID
    } else {
        LEGACY_SPL_TOKEN_PROGRAM_ID
    };
    let asset_id = if native { M31(1) } else { M31(77) };

    let (master_key, _) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
    let lanes: [Pubkey; 8] = core::array::from_fn(|i| {
        pool_v1_pair_forest_lane_address(&POOL, &master_key, i as u8)
            .unwrap()
            .0
    });
    let pages0: [Pubkey; 8] = core::array::from_fn(|i| {
        pool_v1_root_page_address(&POOL, &lanes[i], 0).0
    });
    let (vault_key, vault_bump) = if native {
        pool_v1_native_vault_address(&POOL, &master_key)
    } else {
        pool_v1_vault_token_account_address(&POOL, &master_key)
    };
    let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);

    let (mut ctrl, reg_key, ent_key) =
        init_svm(pin9_pool, verifier_elf, noop_elf, native, master_key, upg_auth_pk)?;
    let (mut upg, _, _) =
        init_svm(pin9_pool, verifier_elf, noop_elf, native, master_key, upg_auth_pk)?;

    let mut tracked_ckpts: Vec<Pubkey> = Vec::new();
    let mut tracked_markers: Vec<Pubkey> = Vec::new();

    let check_all = |step: &str,
                     ctrl: &LiteSVM,
                     upg: &LiteSVM,
                     ckpts: &[Pubkey],
                     markers: &[Pubkey]|
     -> Result<()> {
        let mut keys: Vec<(String, Pubkey)> = vec![
            ("master".into(), master_key),
            ("vault".into(), vault_key),
            ("dest".into(), DEST),
            ("payout".into(), PAYOUT),
        ];
        if !native {
            keys.push(("src_token".into(), SRC_TOKEN));
        }
        for i in 0..8 {
            keys.push((format!("lane_{i}"), lanes[i]));
            keys.push((format!("page0_{i}"), pages0[i]));
        }
        for (i, k) in ckpts.iter().enumerate() {
            keys.push((format!("ckpt_{i}"), *k));
        }
        for (i, k) in markers.iter().enumerate() {
            keys.push((format!("marker_{i}"), *k));
        }
        let refs: Vec<(&str, Pubkey)> = keys.iter().map(|(s, k)| (s.as_str(), *k)).collect();
        assert_accounts_equal(step, ctrl, upg, &refs)
    };

    let mut steps_log = Vec::new();
    let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();

    // ==================== PHASE 1: PIN-9 STATE CREATION ====================
    // 1. AS2I
    let init = PoolInitializationV1 {
        asset_mint: asset_mint.to_bytes(),
        token_program: token_prog.to_bytes(),
        deployment_domain: DOMAIN,
        asset_id,
        verifier_policy: VerifierPolicyV1 {
            registry_program: REGISTRY.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: POLICY,
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
        },
    };
    let mut init_accs = vec![meta(master_key, false, true)];
    for l in lanes {
        init_accs.push(meta(l, false, true));
    }
    if native {
        init_accs.push(meta(vault_key, false, true));
    } else {
        init_accs.push(meta(MINT_241, false, false));
        init_accs.push(meta(vault_key, false, true));
        init_accs.push(meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
    }
    init_accs.push(meta(payer_pk, true, true));
    init_accs.push(meta(SYSTEM, false, false));
    let init_ix = Instruction {
        program_id: addr(POOL),
        accounts: init_accs,
        data: encode_pair_forest_initialize_w24_instruction(&init)
            .map_err(|e| anyhow!("{e:?}"))?
            .to_vec(),
    };
    let (c_cu, _) = send_signed_tx(&mut ctrl, &[init_ix.clone()], &[&payer], STRICT_LIMIT)?;
    let (u_cu, _) = send_signed_tx(&mut upg, &[init_ix], &[&payer], STRICT_LIMIT)?;
    check_all("phase1_as2i", &ctrl, &upg, &tracked_ckpts, &tracked_markers)?;
    steps_log.push(serde_json::json!({
        "phase": 1, "op": "AS2I", "label": "init",
        "ctrl_cu": c_cu, "upg_cu": u_cu, "delta_cu": u_cu as i64 - c_cu as i64,
        "state_byte_identical": true,
    }));

    // Helper for AS2D on both instances
    let do_deposit_both = |ctrl: &mut LiteSVM,
                           upg: &mut LiteSVM,
                           lane_leaves: &mut [Vec<Digest24>; 8],
                           tracked_ckpts: &[Pubkey],
                           tracked_markers: &[Pubkey],
                           steps_log: &mut Vec<serde_json::Value>,
                           phase: u32,
                           label: &str,
                           nk: Digest24,
                           lane_id: u8,
                           amount: u32|
     -> Result<NoteRecord> {
        let owner = pin8_owner(&nk);
        let expected_leaf_index = lane_leaves[usize::from(lane_id)].len() as u64;
        let salt = derive_deposit_salt_24(lane_id, expected_leaf_index);
        let cm = note_commitment_24(&owner, amount, asset_id, &salt);
        let lane_pk = lanes[usize::from(lane_id)];
        let page0 = pages0[usize::from(lane_id)];
        let is_genesis = expected_leaf_index == 0;
        let data = encode_pair_forest_deposit_w24_instruction(&owner, amount, lane_id, expected_leaf_index)?.to_vec();
        let (ix, signers_vec): (Instruction, Vec<&Keypair>) = if native {
            (
                Instruction {
                    program_id: addr(POOL),
                    accounts: vec![
                        meta(master_key, false, false),
                        meta(lane_pk, false, true),
                        meta(page0, false, true),
                        meta(payer_pk, true, true),
                        meta(vault_key, false, true),
                        meta(SYSTEM, false, false),
                    ],
                    data,
                },
                vec![&payer],
            )
        } else {
            let mut accs = vec![
                meta(master_key, false, false),
                meta(lane_pk, false, true),
                meta(page0, false, true),
                meta(MINT_241, false, false),
                meta(SRC_TOKEN, false, true),
                meta(dep_auth_pk, true, false),
                meta(vault_key, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            ];
            if is_genesis {
                accs.push(meta(payer_pk, true, true));
                accs.push(meta(SYSTEM, false, false));
            }
            (
                Instruction {
                    program_id: addr(POOL),
                    accounts: accs,
                    data,
                },
                vec![&payer, &dep_auth],
            )
        };
        let (c_cu, _) = send_signed_tx(ctrl, &[ix.clone()], &signers_vec, STRICT_LIMIT)?;
        let (u_cu, _) = send_signed_tx(upg, &[ix], &signers_vec, STRICT_LIMIT)?;
        check_all(label, ctrl, upg, tracked_ckpts, tracked_markers)?;
        let pair_leaf = PairLeafWitness24::single_output(cm).map_err(|_| anyhow!("pair_leaf"))?;
        lane_leaves[usize::from(lane_id)].push(pair_leaf.leaf_digest());
        let lane_root = PairForestLaneState24::decode(&upg.get_account(&addr(lane_pk)).unwrap().data)
            .unwrap()
            .tree
            .root;
        steps_log.push(serde_json::json!({
            "phase": phase, "op": "AS2D", "label": label, "lane": lane_id, "leaf_index": expected_leaf_index,
            "ctrl_cu": c_cu, "upg_cu": u_cu, "delta_cu": u_cu as i64 - c_cu as i64,
            "lane_root_sha256": sha_hex(&encode_digest24_canonical(&lane_root)),
            "state_byte_identical": true,
        }));
        Ok(NoteRecord {
            nk,
            salt,
            value: amount,
            pair_leaf,
            selected_second: false,
            lane: lane_id,
            leaf_index: expected_leaf_index,
        })
    };

    // Helper for AS2C on both instances
    let do_ckpt_both = |ctrl: &mut LiteSVM,
                        upg: &mut LiteSVM,
                        tracked_ckpts: &mut Vec<Pubkey>,
                        tracked_markers: &[Pubkey],
                        steps_log: &mut Vec<serde_json::Value>,
                        phase: u32,
                        label: &str,
                        seq: u64|
     -> Result<(Pubkey, PairForestCheckpoint24, [Digest24; 8])> {
        let (ckpt_pk, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, seq);
        let mut accs = vec![meta(master_key, false, true)];
        for l in lanes {
            accs.push(meta(l, false, false));
        }
        accs.push(meta(ckpt_pk, false, true));
        accs.push(meta(payer_pk, true, true));
        accs.push(meta(SYSTEM, false, false));
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: accs,
            data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
        };
        let (c_cu, _) = send_signed_tx(ctrl, &[ix.clone()], &[&payer], STRICT_LIMIT)?;
        let (u_cu, _) = send_signed_tx(upg, &[ix], &[&payer], STRICT_LIMIT)?;
        tracked_ckpts.push(ckpt_pk);
        check_all(label, ctrl, upg, tracked_ckpts, tracked_markers)?;
        let ckpt = PairForestCheckpoint24::decode(&upg.get_account(&addr(ckpt_pk)).unwrap().data)
            .map_err(|_| anyhow!("ckpt decode"))?;
        let lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
            PairForestLaneState24::decode(&upg.get_account(&addr(lanes[i])).unwrap().data)
                .unwrap()
                .tree
                .root
        });
        ensure!(
            ckpt.sequence == seq && ckpt.global_root == pair_forest_global_root_24(&lane_roots),
            "global root mismatch on {label}"
        );
        steps_log.push(serde_json::json!({
            "phase": phase, "op": "AS2C", "label": label, "sequence": seq,
            "ctrl_cu": c_cu, "upg_cu": u_cu, "delta_cu": u_cu as i64 - c_cu as i64,
            "global_root_sha256": sha_hex(&encode_digest24_canonical(&ckpt.global_root)),
            "state_byte_identical": true,
        }));
        Ok((ckpt_pk, ckpt, lane_roots))
    };

    // Helper for ASQ2 on both instances (returns optional recipient NoteRecord for transfers, plus (marker_key, ixs))
    #[allow(clippy::too_many_arguments)]
    let do_spend_both = |ctrl: &mut LiteSVM,
                         upg: &mut LiteSVM,
                         lane_leaves: &mut [Vec<Digest24>; 8],
                         tracked_ckpts: &[Pubkey],
                         tracked_markers: &mut Vec<Pubkey>,
                         steps_log: &mut Vec<serde_json::Value>,
                         rng: &mut Rng,
                         phase: u32,
                         label: &str,
                         note: &NoteRecord,
                         ckpt_pk: Pubkey,
                         ckpt: &PairForestCheckpoint24,
                         ckpt_lane_roots: &[Digest24; 8],
                         ckpt_lane_leaves: &[Vec<Digest24>; 8],
                         withdrawal: bool,
                         wd_or_rec_amount: u32,
                         fee: u32,
                         cur_slot: u64|
     -> Result<(Option<NoteRecord>, Pubkey, Vec<Instruction>)> {
        let mem_sibs = compute_lane_merkle_siblings(
            &ckpt_lane_leaves[usize::from(note.lane)],
            note.leaf_index as usize,
            ckpt_lane_roots[usize::from(note.lane)],
        )?;
        let super_sibs = compute_super_root_siblings(ckpt_lane_roots, usize::from(note.lane));
        let input_w = PairInputNoteWitness24 {
            auth_secret: SK,
            nullifier_key: note.nk,
            value: note.value,
            salt: note.salt,
            pair_leaf: note.pair_leaf,
            selected_second: note.selected_second,
            membership_siblings: mem_sibs,
            membership_index: note.leaf_index as u32,
            input_lane: note.lane,
            super_root_siblings: super_sibs,
        };
        let nullifier = derive_nullifier_24(&note.nk, &note.salt);
        let (change_salt, recipient_salt) = derive_output_salts_24(&note.nk, &note.salt);
        let output_lane = pair_forest_output_lane_24(&nullifier).map_err(|_| anyhow!("out lane"))?;
        let lane_key = lanes[usize::from(output_lane)];
        let (page_key, page_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
        let nf_bytes = encode_digest24_canonical(&nullifier);
        let (marker_key, _) =
            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes)
                .map_err(|e| anyhow!("marker address: {e:?}"))?;

        let live_lane = PairForestLaneState24::decode(&upg.get_account(&addr(lane_key)).unwrap().data)
            .map_err(|_| anyhow!("live lane decode"))?;
        let snapshot = PairLiveSnapshot24 {
            pool: master_key.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: live_lane.tree.next_leaf_index,
            next_pair_index: live_lane.tree.next_leaf_index,
            current_root: live_lane.tree.root,
            frontier: live_lane.tree.frontier,
        };

        let (carrier_data, delivery_digest) = make_carrier_payload(withdrawal);
        let fee_payout = if fee > 0 { PAYOUT.to_bytes() } else { [0u8; 32] };
        let expiry_slot = expiry_slot_after_24(cur_slot, DEFAULT_EXPIRY_WINDOW_SLOTS_24);

        let (trace, stmt, out_leaf, rec_note_opt) = if withdrawal {
            let chg_w = OutputNoteWitness24 {
                owner_key: rng.digest24(),
                value: note.value - wd_or_rec_amount - fee,
            };
            let chg_cm = note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt);
            let pub_w = WithdrawalPublic24 {
                expiry_slot,
                pool: master_key.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: ckpt.sequence,
                anchor_root: ckpt.global_root,
                nullifier,
                asset_id,
                amount: wd_or_rec_amount,
                destination_token_account: DEST.to_bytes(),
                change_commitment: chg_cm,
                fee_amount: fee,
                fee_payout_token_account: fee_payout,
                delivery_digest,
            };
            let (t, s) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, ckpt.sequence)
                .map_err(|_| anyhow!("wtrace"))?;
            let pl = PairLeafWitness24::single_output(chg_cm).map_err(|_| anyhow!("pl"))?;
            (t, s, pl, None)
        } else {
            let rec_nk = rng.digest24();
            let rec_owner = pin8_owner(&rec_nk);
            let rec_w = OutputNoteWitness24 {
                owner_key: rec_owner,
                value: wd_or_rec_amount,
            };
            let chg_w = OutputNoteWitness24 {
                owner_key: rng.digest24(),
                value: note.value - wd_or_rec_amount - fee,
            };
            let rec_cm = note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &recipient_salt);
            let chg_cm = note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt);
            let pub_t = PrivateTransferPublic24 {
                expiry_slot,
                pool: master_key.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: ckpt.sequence,
                anchor_root: ckpt.global_root,
                nullifier,
                asset_id,
                recipient_commitment: rec_cm,
                change_commitment: chg_cm,
                fee_amount: fee,
                fee_payout_token_account: fee_payout,
                delivery_digest,
            };
            let (t, s) =
                build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, ckpt.sequence)
                    .map_err(|_| anyhow!("ttrace"))?;
            let pl = PairLeafWitness24::two_outputs(rec_cm, chg_cm).map_err(|_| anyhow!("pl"))?;
            let rec_note = NoteRecord {
                nk: rec_nk,
                salt: recipient_salt,
                value: wd_or_rec_amount,
                pair_leaf: pl,
                selected_second: false,
                lane: output_lane,
                leaf_index: snapshot.next_pair_index,
            };
            (t, s, pl, Some(rec_note))
        };

        fs::create_dir_all(cache_dir)?;
        let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
        let cache_path = cache_dir.join(format!("upg-{asset}-{label}-{}.bin", &stmt_sha[..16]));
        let proof = if cache_path.exists() {
            fs::read(&cache_path)?
        } else {
            let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(
                &stmt,
                &trace,
                Variant::S2,
                HOST_HASH,
                &[1u8; 32],
            )
            .map_err(|e| anyhow!("prove {label}: {e:?}"))?;
            fs::write(&cache_path, &p)?;
            p
        };
        f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH))
            .map_err(|e| anyhow!("host verify {label}: {e:?}"))?;

        let mut proof_acct_data = Vec::with_capacity(848 + proof.len());
        proof_acct_data.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
        proof_acct_data.extend_from_slice(&proof);
        put(ctrl, PROOF_KEY, SYSTEM, 500_000_000, proof_acct_data.clone())?;
        put(upg, PROOF_KEY, SYSTEM, 500_000_000, proof_acct_data)?;

        let mut accounts = vec![
            meta(master_key, false, false),
            meta(ckpt_pk, false, false),
            meta(lane_key, false, true),
            meta(page_key, false, true),
            meta(marker_key, false, true),
            meta(payer_pk, true, true),
            meta(SYSTEM, false, false),
            meta(reg_key, false, false),
            meta(ent_key, false, false),
            meta(VERIFIER, false, false),
            meta(PROOF_KEY, false, false),
        ];
        if native {
            if withdrawal {
                accounts.extend([meta(vault_key, false, true), meta(DEST, false, true)]);
            } else if fee > 0 {
                accounts.push(meta(vault_key, false, true));
            }
            if fee > 0 {
                accounts.push(meta(PAYOUT, false, true));
            }
        } else if withdrawal {
            accounts.extend([
                meta(MINT_241, false, false),
                meta(vault_key, false, true),
                meta(DEST, false, true),
                meta(auth_key, false, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            ]);
            if fee > 0 {
                accounts.push(meta(PAYOUT, false, true));
            }
        } else if fee > 0 {
            accounts.extend([
                meta(MINT_241, false, false),
                meta(vault_key, false, true),
                meta(auth_key, false, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(PAYOUT, false, true),
            ]);
        }
        accounts.push(meta(VCHECK, false, false));
        accounts.push(meta(solana_program::sysvar::instructions::ID, false, false));

        let req = PairForestTerminalRequest24 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool: POOL.to_bytes(),
            output_lane,
            checkpoint_sequence: ckpt.sequence,
            payment: stmt.payment,
        };
        let has_custody = withdrawal || fee > 0;
        let hint_vault_auth = if !native && has_custody {
            vault_auth_bump
        } else {
            0
        };
        let hint_vault = if has_custody { vault_bump } else { 0 };
        let mut ix_data = req.encode().map_err(|_| anyhow!("req enc"))?.to_vec();
        ix_data.extend_from_slice(&[page_bump, 0u8, hint_vault_auth, hint_vault]);
        let ixs = vec![
            Instruction {
                program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
                accounts: vec![meta(payer_pk, true, false)],
                data: carrier_data,
            },
            Instruction {
                program_id: addr(POOL),
                accounts,
                data: ix_data,
            },
        ];
        let (c_cu, _) = send_signed_tx(ctrl, &ixs, &[&payer], STRICT_LIMIT)?;
        let (u_cu, _) = send_signed_tx(upg, &ixs, &[&payer], STRICT_LIMIT)?;
        tracked_markers.push(marker_key);
        check_all(label, ctrl, upg, tracked_ckpts, tracked_markers)?;
        lane_leaves[usize::from(output_lane)].push(out_leaf.leaf_digest());
        let after_lane =
            PairForestLaneState24::decode(&upg.get_account(&addr(lane_key)).unwrap().data)
                .unwrap();
        ensure!(
            after_lane.tree.root == stmt.transition.candidate_afterstate.next_root,
            "afterstate root mismatch on {label}"
        );
        steps_log.push(serde_json::json!({
            "phase": phase, "op": if withdrawal { "ASQ2-withdrawal" } else { "ASQ2-transfer" },
            "label": label, "output_lane": output_lane, "fee": fee,
            "ctrl_cu": c_cu, "upg_cu": u_cu, "delta_cu": u_cu as i64 - c_cu as i64,
            "proof_sha256": sha_hex(&proof),
            "afterstate_root_sha256": sha_hex(&encode_digest24_canonical(&after_lane.tree.root)),
            "state_byte_identical": true,
        }));
        Ok((rec_note_opt, marker_key, ixs))
    };

    // Pre-upgrade deposits across multiple lanes (leave lane 3 empty until post-upgrade so we test both
    // continuing populated lanes AND creating a brand-new lane page after upgrade).
    // Wait: ensure every non-3 lane has page 0 initialized, and pick pre-upgrade spend note whose
    // output_lane != 3.
    let mut pre_nk0 = rng.digest24();
    loop {
        let s0 = derive_deposit_salt_24(0, 0);
        let nf = derive_nullifier_24(&pre_nk0, &s0);
        if pair_forest_output_lane_24(&nf).unwrap() != 3 {
            break;
        }
        pre_nk0 = rng.digest24();
    }
    let pre_note_l0_0 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 1, "pre_dep_lane0_0", pre_nk0, 0, 1000)?;
    let _pre_note_l0_1 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 1, "pre_dep_lane0_1", rng.digest24(), 0, 800)?;
    let pre_note_l1_0 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 1, "pre_dep_lane1_0", rng.digest24(), 1, 1000)?;
    let _pre_note_l2_0 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 1, "pre_dep_lane2_0", rng.digest24(), 2, 500)?;
    let _pre_note_l2_1 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 1, "pre_dep_lane2_1", rng.digest24(), 2, 750)?;
    for l in [4u8, 5, 6, 7] {
        let _ = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 1, &format!("pre_dep_lane{l}_0"), rng.digest24(), l, 250)?;
    }

    // Pre-upgrade Checkpoint 0
    let (ckpt0_pk, ckpt0, ckpt0_roots) =
        do_ckpt_both(&mut ctrl, &mut upg, &mut tracked_ckpts, &tracked_markers, &mut steps_log, 1, "pre_ckpt_0", 0)?;
    let ckpt0_leaves = lane_leaves.clone();

    // Pre-upgrade ASQ2 private transfer (creates a live nullifier marker before upgrade!)
    let (_pre_rec, _pre_marker, pre_spend_ixs) = do_spend_both(
        &mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &mut tracked_markers, &mut steps_log,
        &mut rng, 1, "pre_transfer_fee37", &pre_note_l0_0,
        ckpt0_pk, &ckpt0, &ckpt0_roots, &ckpt0_leaves, false, 600, 37, 150,
    )?;

    // Pre-upgrade Checkpoint 1
    let (_ckpt1_pk, _ckpt1, _ckpt1_roots) =
        do_ckpt_both(&mut ctrl, &mut upg, &mut tracked_ckpts, &tracked_markers, &mut steps_log, 1, "pre_ckpt_1", 1)?;

    // ==================== IN-PLACE UPGRADE ====================
    // Advance past deployment slot 150 before ExtendProgram (BPFLoaderUpgradeable requires
    // clock.slot > programdata.slot), then advance again before Upgrade and after Upgrade.
    upg.warp_to_slot(151);
    let (extend_cu, upgrade_cu, added_bytes) =
        perform_inplace_upgrade(&mut upg, swap_pool, pin9_pool.len())?;
    // Advance both instances to slot 154 so BPFLoaderUpgradeable's 1-slot delay visibility passes
    // and both instances share the exact same clock slot.
    ctrl.warp_to_slot(154);
    upg.warp_to_slot(154);
    // Confirm all pool state accounts are untouched by the upgrade!
    check_all("immediately_after_upgrade", &ctrl, &upg, &tracked_ckpts, &tracked_markers)?;

    // ==================== PHASE 2: POST-UPGRADE OPERATIONS ====================
    // 1. Deposit into already-populated lane 0 (continuing PIN-9 frontier)
    let _post_dep_l0 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 2, "post_dep_lane0_cont", rng.digest24(), 0, 1200)?;
    // 2. Deposit into previously empty lane 3 (genesis page 0 created under swap ELF!)
    let post_dep_l3 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 2, "post_dep_lane3_fresh", rng.digest24(), 3, 1000)?;
    // 3. Deposit into already-populated lane 2
    let _post_dep_l2 = do_deposit_both(&mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &tracked_markers, &mut steps_log, 2, "post_dep_lane2_cont", rng.digest24(), 2, 900)?;

    // 4. Post-upgrade Checkpoint 2 (global root combines pre-upgrade and post-upgrade lane roots)
    let (ckpt2_pk, ckpt2, ckpt2_roots) =
        do_ckpt_both(&mut ctrl, &mut upg, &mut tracked_ckpts, &tracked_markers, &mut steps_log, 2, "post_ckpt_2", 2)?;
    let ckpt2_leaves = lane_leaves.clone();

    // 5. Post-upgrade private transfer spending PRE-UPGRADE note (lane 1 leaf 0) against POST-UPGRADE Checkpoint 2
    let (post_rec_opt, _, _) = do_spend_both(
        &mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &mut tracked_markers, &mut steps_log,
        &mut rng, 2, "post_transfer_pre_note_fee37", &pre_note_l1_0,
        ckpt2_pk, &ckpt2, &ckpt2_roots, &ckpt2_leaves, false, 600, 37, 152,
    )?;
    let post_rec = post_rec_opt.expect("transfer must produce recipient note");

    // 6. Post-upgrade Checkpoint 3 (captures output of post-upgrade transfer)
    let (ckpt3_pk, ckpt3, ckpt3_roots) =
        do_ckpt_both(&mut ctrl, &mut upg, &mut tracked_ckpts, &tracked_markers, &mut steps_log, 2, "post_ckpt_3", 3)?;
    let ckpt3_leaves = lane_leaves.clone();

    // 7. Post-upgrade withdrawal spending POST-UPGRADE deposit (lane 3 leaf 0) against Checkpoint 3
    let _ = do_spend_both(
        &mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &mut tracked_markers, &mut steps_log,
        &mut rng, 2, "post_withdrawal_post_deposit_fee37", &post_dep_l3,
        ckpt3_pk, &ckpt3, &ckpt3_roots, &ckpt3_leaves, true, 400, 37, 152,
    )?;

    // 8. Post-upgrade withdrawal spending recipient note created by POST-UPGRADE transfer (multi-hop continuity!)
    let _ = do_spend_both(
        &mut ctrl, &mut upg, &mut lane_leaves, &tracked_ckpts, &mut tracked_markers, &mut steps_log,
        &mut rng, 2, "post_withdrawal_transfer_output_fee37", &post_rec,
        ckpt3_pk, &ckpt3, &ckpt3_roots, &ckpt3_leaves, true, 250, 37, 152,
    )?;

    // 9. Post-upgrade double-spend check: replaying the pre-upgrade nullifier must fail identically
    let c_replay = send_signed_tx(&mut ctrl, &pre_spend_ixs, &[&payer], STRICT_LIMIT);
    let u_replay = send_signed_tx(&mut upg, &pre_spend_ixs, &[&payer], STRICT_LIMIT);
    ensure!(c_replay.is_err() && u_replay.is_err(), "pre-upgrade nullifier replay must be rejected");
    check_all("post_pre_nullifier_replay_rejected", &ctrl, &upg, &tracked_ckpts, &tracked_markers)?;

    println!("[{asset}] IN-PLACE UPGRADE REHEARSAL PASSED: extend={extend_cu} CU (+{added_bytes} B), upgrade={upgrade_cu} CU, all {} steps byte-identical", steps_log.len());

    Ok(serde_json::json!({
        "asset": asset,
        "upgrade": {
            "extend_bytes": added_bytes,
            "extend_cu": extend_cu,
            "upgrade_cu": upgrade_cu,
            "pre_elf_sha256": sha_hex(pin9_pool),
            "post_elf_sha256": sha_hex(swap_pool),
            "pre_nullifier_replay_rejected": true,
        },
        "steps": steps_log,
    }))
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() >= 6,
        "usage: v2_swap_upgrade <pin9_pool.so> <swap_pool.so> <verifier.so> <noop.so> <out.json> [cache_dir]"
    );
    let pin9_pool = fs::read(&args[1])?;
    let swap_pool = fs::read(&args[2])?;
    let verifier_elf = fs::read(&args[3])?;
    let noop_elf = fs::read(&args[4])?;
    let out_path = &args[5];
    let cache_dir = args
        .get(6)
        .map(Path::new)
        .unwrap_or_else(|| Path::new("upgrade-cache"));

    let sol = run_rehearsal(&pin9_pool, &swap_pool, &verifier_elf, &noop_elf, cache_dir, true, 0x24_90_00_01)?;
    let spl = run_rehearsal(&pin9_pool, &swap_pool, &verifier_elf, &noop_elf, cache_dir, false, 0x24_90_00_02)?;

    let out = serde_json::json!({
        "pin9_pool_sha256": sha_hex(&pin9_pool),
        "swap_pool_sha256": sha_hex(&swap_pool),
        "verifier_sha256": sha_hex(&verifier_elf),
        "noop_sha256": sha_hex(&noop_elf),
        "pools": [sol, spl],
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
    println!("UPGRADE REHEARSAL COMPLETE -> {out_path}");
    Ok(())
}
