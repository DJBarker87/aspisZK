//! End-to-end signed LiteSVM genesis lifecycle + 8-payment matrix for Aspis V2-PIN-4.
//!
//! Zero pre-seeded pool state: every Pool master, all 8 width-24 lane accounts,
//! native/SPL vault, `RP24` root-history pages, width-24 checkpoints, and
//! `ASNF24V1` nullifier markers are created strictly via signed `AS2I`, `AS2D`,
//! `AS2C`, and `ASQ2` transactions under the strict `1,299,999`-CU limit with
//! transaction signature verification enabled.
//!
//! Usage: v2_pin4_lifecycle_matrix <aspis_pool.so> <verifier.so> <spl_noop.so> <out.json> [cache_dir]

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_initialize_w24_instruction,
    pool_v1_pair_forest_nullifier_marker_24_address, NULLIFIER_MARKER_24_BYTES,
    NULLIFIER_MARKER_24_MAGIC,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, IncrementalMerkleTree24,
    OutputNoteWitness24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PairInputNoteWitness24,
    PairLeafWitness24, PairLiveSnapshot24, PrivateTransferPublic24, WithdrawalPublic24,
    ROOT_PAGE_24_HEADER_BYTES,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24, derive_owner_key_24,
    encode_digest24_canonical, merkle_node_compress_24,
    note_commitment_24, pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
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
const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const SRC_TOKEN: Pubkey = Pubkey::new_from_array([0x51; 32]);
const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const STRICT_LIMIT: u32 = 1_299_999;

const PROFILE: [u8; 32] = [
    0xa7, 0x6c, 0x58, 0x25, 0x64, 0x31, 0xfa, 0x20, 0x9a, 0xfa, 0xf1, 0xd7, 0x48, 0xf7, 0x69, 0x35,
    0xb4, 0xad, 0x51, 0x1e, 0xb6, 0xbe, 0x68, 0x61, 0x8e, 0x31, 0xd5, 0xb9, 0xd8, 0x02, 0xac, 0x54,
];
const RELEASE: [u8; 32] = [
    0x24, 0xb8, 0x04, 0x57, 0xb2, 0x13, 0x0e, 0xc7, 0x78, 0xfa, 0x24, 0x9c, 0xd1, 0x76, 0xb7, 0x8b,
    0x9f, 0xe3, 0x2c, 0xb7, 0x76, 0xc2, 0x43, 0xf3, 0x04, 0x14, 0x92, 0xa8, 0x97, 0x31, 0x91, 0xe5,
];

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

fn signer() -> &'static Keypair {
    static KEY: std::sync::OnceLock<Keypair> = std::sync::OnceLock::new();
    KEY.get_or_init(|| {
        let path = std::env::var_os("SIM_SIGNER").expect("SIM_SIGNER env var required");
        solana_keypair::read_keypair_file(path).expect("read SIM_SIGNER keypair")
    })
}

fn sim_payer() -> Pubkey {
    Pubkey::new_from_array(signer().pubkey().to_bytes())
}

fn meta(k: Pubkey, s: bool, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(addr(k), s)
    } else {
        AccountMeta::new_readonly(addr(k), s)
    }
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

fn token_balance(s: &LiteSVM, k: Pubkey, native: bool) -> u64 {
    let a = s.get_account(&addr(k)).expect("account missing");
    if native {
        a.lamports
    } else {
        u64::from_le_bytes(a.data[64..72].try_into().unwrap())
    }
}

fn compute_lane_merkle_siblings(leaves: &[Digest24], leaf_index: usize, expected_root: Digest24) -> Result<[Digest24; 20]> {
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

fn send_signed_tx(
    s: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair],
    cu_limit: u32,
) -> Result<(u64, usize, Vec<u8>)> {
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
    let tx_bytes = wincode::serialize(&tx)?.len();
    let res = s
        .send_transaction(tx)
        .map_err(|e| anyhow!("tx failed: {e:?}"))?;
    Ok((res.compute_units_consumed, tx_bytes, res.return_data.data))
}

struct DepositedNote {
    nk: Digest24,
    salt: Digest24,
    value: u32,
    pair_leaf: PairLeafWitness24,
    lane: u8,
    leaf_index: u64,
}

struct PoolRunOutput {
    init_cu: u64,
    deposit_cus: Vec<(String, u64)>,
    ckpt0_cu: u64,
    ckpt1_cu: u64,
    payment_cases: Vec<serde_json::Value>,
}

fn run_genesis_pool(
    pool_elf: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
    cache_dir: &Path,
    native: bool,
    seed: u64,
) -> Result<PoolRunOutput> {
    let asset_label = if native { "SOL" } else { "SPL" };
    let mut rng = Rng(seed);
    let payer_pk = sim_payer();
    let dep_auth = Keypair::new();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());

    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT };
    let token_prog = if native {
        NATIVE_SOL_TOKEN_PROGRAM_ID
    } else {
        LEGACY_SPL_TOKEN_PROGRAM_ID
    };
    let asset_id = if native { M31(1) } else { M31(77) };
    let unit: u64 = if native { 1_000_000 } else { 1_000 };

    let (master_key, _master_bump) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
    let lanes: [Pubkey; 8] = core::array::from_fn(|i| {
        pool_v1_pair_forest_lane_address(&POOL, &master_key, i as u8)
            .unwrap()
            .0
    });
    let (vault_key, vault_bump) = if native {
        pool_v1_native_vault_address(&POOL, &master_key)
    } else {
        pool_v1_vault_token_account_address(&POOL, &master_key)
    };
    let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);

    // Fresh LiteSVM world: ZERO pre-seeded pool accounts (master, lanes, vault, pages, checkpoints).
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
    s.add_program(addr(POOL), pool_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(VERIFIER), verifier_elf)
        .map_err(|e| anyhow!("{e:?}"))?;

    let put = |s: &mut LiteSVM, k: Pubkey, owner: Pubkey, lamports: u64, data: Vec<u8>| -> Result<()> {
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
    };

    // Fund payer + external user accounts + immutable verifier registry (non-pool infrastructure)
    put(&mut s, payer_pk, SYSTEM, 500_000_000_000, vec![])?;
    let loader = solana_program::bpf_loader_upgradeable::id();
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

    const NATIVE_EXT_INIT: u64 = 10_000_000;
    if native {
        put(&mut s, PAYOUT, SYSTEM, NATIVE_EXT_INIT, vec![])?;
        put(&mut s, DEST, SYSTEM, NATIVE_EXT_INIT, vec![])?;
    } else {
        put(&mut s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6))?;
        put(
            &mut s,
            SRC_TOKEN,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT, dep_auth_pk, 50_000 * unit),
        )?;
        put(
            &mut s,
            PAYOUT,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT, payer_pk, 17 * unit),
        )?;
        put(
            &mut s,
            DEST,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT, payer_pk, 23 * unit),
        )?;
    }

    // Confirm ZERO pool accounts exist before AS2I!
    ensure!(s.get_account(&addr(master_key)).is_none(), "master must not exist before AS2I");
    ensure!(s.get_account(&addr(vault_key)).is_none(), "vault must not exist before AS2I");
    for l in lanes {
        ensure!(s.get_account(&addr(l)).is_none(), "lane must not exist before AS2I");
    }

    // ==================== STEP 1: AS2I INITIALIZE ====================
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
        init_accs.push(meta(MINT, false, false));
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
    let (init_cu, _, _) = send_signed_tx(&mut s, &[init_ix], &[signer()], STRICT_LIMIT)?;
    ensure!(init_cu <= STRICT_LIMIT as u64);
    let m_after_init = decode_pool_v1_pair_forest_master_v1(
        &s.get_account(&addr(master_key)).unwrap().data,
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    ensure!(
        m_after_init.initialized_lane_mask == 0xFF
            && !m_after_init.has_checkpoint
            && m_after_init.next_checkpoint_sequence == 0
    );
    for i in 0..8 {
        let l = PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data)
            .map_err(|_| anyhow!("lane decode"))?;
        ensure!(
            l.lane_id == i as u8
                && l.tree.next_leaf_index == 0
                && l.tree.root == PAIR_EMPTY_ROOTS_24[20]
        );
    }
    let vault_rent_initial = if native {
        s.get_account(&addr(vault_key)).unwrap().lamports
    } else {
        0
    };
    println!("  [{asset_label}] AS2I initialize OK: CU={init_cu}/{STRICT_LIMIT}");

    // ==================== STEP 2: AS2D DEPOSITS ====================
    let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();
    let mut deposit_cus = Vec::new();
    let mut total_deposited_units: u64 = 0;

    let mut do_deposit = |s: &mut LiteSVM,
                          lane_leaves: &mut [Vec<Digest24>; 8],
                          nk: Digest24,
                          lane_id: u8,
                          amount: u32,
                          label: &str|
     -> Result<DepositedNote> {
        let owner = derive_owner_key_24(&nk);
        let expected_leaf_index = lane_leaves[usize::from(lane_id)].len() as u64;
        let salt = derive_deposit_salt_24(lane_id, expected_leaf_index);
        let cm = note_commitment_24(&owner, amount, asset_id, &salt);
        let lane_pk = lanes[usize::from(lane_id)];
        let page0 = pool_v1_root_page_address(&POOL, &lane_pk, 0).0;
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
                vec![signer()],
            )
        } else {
            let mut accs = vec![
                meta(master_key, false, false),
                meta(lane_pk, false, true),
                meta(page0, false, true),
                meta(MINT, false, false),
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
                vec![signer(), &dep_auth],
            )
        };
        s.expire_blockhash();
        let (cu, _, _) = send_signed_tx(s, &[ix], &signers_vec, STRICT_LIMIT)?;
        ensure!(cu <= STRICT_LIMIT as u64);
        let pair_leaf = PairLeafWitness24::single_output(cm).map_err(|_| anyhow!("pair_leaf"))?;
        let leaf_idx = lane_leaves[usize::from(lane_id)].len() as u64;
        lane_leaves[usize::from(lane_id)].push(pair_leaf.leaf_digest());
        total_deposited_units += u64::from(amount);
        deposit_cus.push((label.to_string(), cu));
        Ok(DepositedNote {
            nk,
            salt,
            value: amount,
            pair_leaf,
            lane: lane_id,
            leaf_index: leaf_idx,
        })
    };

    // Deposit 4 spendable 1,000-unit notes (one per payment case).
    // Notes 0 and 1 intentionally share the SAME owner and lane 0 so AS2D proves
    // Pool-derived deposit salts are distinct across sequential deposits (indices 0 and 1).
    let shared_nk = rng.digest24();
    let mut spend_notes = Vec::with_capacity(4);
    for idx in 0..4usize {
        let nk = if idx < 2 { shared_nk } else { rng.digest24() };
        let lane_id = if idx < 2 { 0u8 } else { idx as u8 };
        let note = do_deposit(
            &mut s,
            &mut lane_leaves,
            nk,
            lane_id,
            1_000,
            &format!("{asset_label}_deposit_spend_{idx}"),
        )?;
        spend_notes.push(note);
    }
    ensure!(
        spend_notes[0].salt != spend_notes[1].salt,
        "{asset_label}: same-owner sequential deposits in lane 0 must receive distinct derived salts"
    );
    // Deposit 1 unit into every remaining empty lane so all 8 lanes have on-chain page 0 created by AS2D
    for target_lane in 0..8usize {
        if !lane_leaves[target_lane].is_empty() {
            continue;
        }
        let nk = rng.digest24();
        let _ = do_deposit(
            &mut s,
            &mut lane_leaves,
            nk,
            target_lane as u8,
            1,
            &format!("{asset_label}_deposit_lane_{target_lane}"),
        )?;
    }
    let expected_vault_after_deps = vault_rent_initial + total_deposited_units * unit;
    ensure!(
        token_balance(&s, vault_key, native) == expected_vault_after_deps,
        "{asset_label}: vault balance mismatch after deposits"
    );
    let max_dep_cu = deposit_cus.iter().map(|(_, c)| *c).max().unwrap_or(0);
    println!(
        "  [{asset_label}] AS2D deposits OK: {} deposits, peak CU={max_dep_cu}/{STRICT_LIMIT}",
        deposit_cus.len()
    );

    // ==================== STEP 3: AS2C CHECKPOINT 0 ====================
    let make_ckpt_ix = |ckpt_pk: Pubkey| -> Instruction {
        let mut accs = vec![meta(master_key, false, true)];
        for l in lanes {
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
    let (ckpt0_key, _ckpt0_bump) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 0);
    s.expire_blockhash();
    let (ckpt0_cu, _, _) = send_signed_tx(&mut s, &[make_ckpt_ix(ckpt0_key)], &[signer()], STRICT_LIMIT)?;
    ensure!(ckpt0_cu <= STRICT_LIMIT as u64);
    let ckpt0 = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0_key)).unwrap().data)
        .map_err(|_| anyhow!("ckpt0 decode"))?;
    let ckpt0_lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
        PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data)
            .unwrap()
            .tree
            .root
    });
    ensure!(
        ckpt0.sequence == 0 && ckpt0.global_root == pair_forest_global_root_24(&ckpt0_lane_roots),
        "{asset_label}: checkpoint 0 global_root mismatch"
    );
    println!("  [{asset_label}] AS2C checkpoint 0 OK: CU={ckpt0_cu}/{STRICT_LIMIT}");

    // ==================== STEP 4: 4 ASQ2 PAYMENTS ====================
    let specs = [
        (false, 0u32, "transfer-fee0"),
        (false, 37u32, "transfer-fee37"),
        (true, 0u32, "withdrawal-fee0"),
        (true, 37u32, "withdrawal-fee37"),
    ];
    let mut payment_cases = Vec::new();
    for (idx, &(withdrawal, fee, op_label)) in specs.iter().enumerate() {
        let case_name = format!("{asset_label}-{op_label}");
        let note = &spend_notes[idx];
        let mem_sibs = compute_lane_merkle_siblings(
            &lane_leaves[usize::from(note.lane)],
            note.leaf_index as usize,
            ckpt0_lane_roots[usize::from(note.lane)],
        )?;
        let super_sibs = compute_super_root_siblings(&ckpt0_lane_roots, usize::from(note.lane));
        let input_w = PairInputNoteWitness24 {
            nullifier_key: note.nk,
            value: note.value,
            salt: note.salt,
            pair_leaf: note.pair_leaf,
            selected_second: false,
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
        let (marker_key, _marker_seed) =
            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes)
                .map_err(|e| anyhow!("marker address: {e:?}"))?;

        // Read live output lane directly from on-chain LiteSVM state
        let live_lane = PairForestLaneState24::decode(
            &s.get_account(&addr(lane_key)).unwrap().data,
        )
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
        let wd_amount = 250u32;
        let (trace, stmt) = if withdrawal {
            let chg_w = OutputNoteWitness24 {
                owner_key: rng.digest24(),
                value: note.value - wd_amount - fee,
            };
            let pub_w = WithdrawalPublic24 {
                pool: master_key.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: ckpt0.global_root,
                nullifier,
                asset_id,
                amount: wd_amount,
                destination_token_account: DEST.to_bytes(),
                change_commitment: note_commitment_24(
                    &chg_w.owner_key,
                    chg_w.value,
                    asset_id,
                    &change_salt,
                ),
                fee_amount: fee,
                fee_payout_token_account: fee_payout,
                delivery_digest,
            };
            build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 0)
                .map_err(|_| anyhow!("wtrace"))?
        } else {
            let rec_w = OutputNoteWitness24 {
                owner_key: rng.digest24(),
                value: 600,
            };
            let chg_w = OutputNoteWitness24 {
                owner_key: rng.digest24(),
                value: note.value - 600 - fee,
            };
            let pub_t = PrivateTransferPublic24 {
                pool: master_key.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: ckpt0.global_root,
                nullifier,
                asset_id,
                recipient_commitment: note_commitment_24(
                    &rec_w.owner_key,
                    rec_w.value,
                    asset_id,
                    &recipient_salt,
                ),
                change_commitment: note_commitment_24(
                    &chg_w.owner_key,
                    chg_w.value,
                    asset_id,
                    &change_salt,
                ),
                fee_amount: fee,
                fee_payout_token_account: fee_payout,
                delivery_digest,
            };
            build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, 0)
                .map_err(|_| anyhow!("ttrace"))?
        };

        // Prove (with disk cache keyed by statement hash)
        fs::create_dir_all(cache_dir)?;
        let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
        let cache_path = cache_dir.join(format!("genesis-{case_name}-{}.bin", &stmt_sha[..16]));
        let proof = if cache_path.exists() {
            fs::read(&cache_path)?
        } else {
            let (p, ranks, attempt) = f5w24_prover::prove_f5w24_fixture_with_ranks(
                &stmt,
                &trace,
                Variant::S2,
                HOST_HASH,
                &[1u8; 32],
            )
            .map_err(|e| anyhow!("prove {case_name}: {e:?}"))?;
            eprintln!(
                "  proved {case_name}: {} bytes, attempt={attempt}, ranks={ranks:?}",
                p.len()
            );
            fs::write(&cache_path, &p)?;
            p
        };
        f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH))
            .map_err(|e| anyhow!("host verify {case_name}: {e:?}"))?;
        let proof_sha = sha_hex(&proof);

        // Stage proof buffer (848 B afterstate + 65,372 B proof)
        let mut proof_acct_data = Vec::with_capacity(848 + proof.len());
        proof_acct_data.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
        proof_acct_data.extend_from_slice(&proof);
        put(&mut s, PROOF_KEY, SYSTEM, 500_000_000, proof_acct_data)?;

        let v_before = token_balance(&s, vault_key, native);
        let p_before = token_balance(&s, PAYOUT, native);
        let d_before = token_balance(&s, DEST, native);

        let mut accounts = vec![
            meta(master_key, false, false),
            meta(ckpt0_key, false, false),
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
                meta(MINT, false, false),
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
                meta(MINT, false, false),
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
            checkpoint_sequence: 0,
            payment: stmt.payment,
        };
        let has_custody = withdrawal || fee > 0;
        let hint_vault_auth = if !native && has_custody { vault_auth_bump } else { 0 };
        let hint_vault = if has_custody { vault_bump } else { 0 };
        let mut ix_data = req.encode().map_err(|_| anyhow!("req enc"))?.to_vec();
        ix_data.extend_from_slice(&[page_bump, 0u8, hint_vault_auth, hint_vault]);
        let pool_ix = Instruction {
            program_id: addr(POOL),
            accounts,
            data: ix_data,
        };
        let carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: carrier_data,
        };

        s.expire_blockhash();
        let (cu, tx_bytes, ret_data) =
            send_signed_tx(&mut s, &[carrier_ix.clone(), pool_ix.clone()], &[signer()], STRICT_LIMIT)?;
        ensure!(cu <= STRICT_LIMIT as u64, "{case_name}: CU {cu} > {STRICT_LIMIT}");

        // Verify exact 888-byte ASR24V01 return data
        let pay_bytes = stmt.payment.encode().map_err(|_| anyhow!("pay enc"))?;
        let expected_binding = terminal_result_binding_hash_24(
            sha_slices,
            &PROFILE,
            &RELEASE,
            &POOL.to_bytes(),
            &DOMAIN,
            output_lane,
            0,
            live_lane.tree.next_leaf_index,
            &pay_bytes,
        );
        let expected_ret = PairForestTerminalResult24 {
            binding_hash: expected_binding,
            afterstate: stmt.transition.candidate_afterstate,
        }
        .encode();
        ensure!(ret_data == expected_ret, "{case_name}: return data mismatch");
        let ret_sha = sha_hex(&ret_data);

        // Verify exact balance deltas
        let wd_u = if withdrawal { u64::from(wd_amount) } else { 0 };
        let v_after = token_balance(&s, vault_key, native);
        let p_after = token_balance(&s, PAYOUT, native);
        let d_after = token_balance(&s, DEST, native);
        ensure!(
            v_before - v_after == (wd_u + u64::from(fee)) * unit
                && p_after - p_before == u64::from(fee) * unit
                && d_after - d_before == wd_u * unit,
            "{case_name}: balance delta mismatch"
        );

        // Verify updated lane, root-history page, and nullifier marker
        let lane_after = PairForestLaneState24::decode(
            &s.get_account(&addr(lane_key)).unwrap().data,
        )
        .map_err(|_| anyhow!("lane decode"))?;
        ensure!(
            lane_after.tree.root == stmt.transition.candidate_afterstate.next_root
                && lane_after.tree.next_leaf_index == live_lane.tree.next_leaf_index + 1
        );
        let page_after = s.get_account(&addr(page_key)).unwrap().data;
        let filled_after = u16::from_le_bytes(page_after[56..58].try_into().unwrap());
        let expected_filled = (live_lane.tree.next_leaf_index + 2) as u16;
        ensure!(
            filled_after == expected_filled,
            "{case_name}: expected filled={expected_filled}, got {filled_after}"
        );
        let slot_off = ROOT_PAGE_24_HEADER_BYTES + usize::from(filled_after - 1) * 40;
        ensure!(
            &page_after[slot_off..slot_off + 40]
                == &encode_digest24_canonical(&stmt.transition.candidate_afterstate.next_root)
        );
        let marker_data = s.get_account(&addr(marker_key)).unwrap().data;
        ensure!(
            marker_data.len() == NULLIFIER_MARKER_24_BYTES
                && &marker_data[0..8] == NULLIFIER_MARKER_24_MAGIC
                && &marker_data[8..48] == &nf_bytes
        );

        // Replay rejection check (fresh blockhash so program executes and returns NullifierAlreadyConsumed)
        let protected = [master_key, ckpt0_key, lane_key, page_key, marker_key, vault_key, PAYOUT, DEST];
        let snap_before: Vec<_> = protected.iter().map(|k| s.get_account(&addr(*k))).collect();
        s.expire_blockhash();
        let replay_res = send_signed_tx(&mut s, &[carrier_ix, pool_ix], &[signer()], STRICT_LIMIT - 1);
        ensure!(replay_res.is_err(), "{case_name}: replay unexpectedly succeeded");
        let replay_err = format!("{}", replay_res.unwrap_err());
        ensure!(
            replay_err.contains("InstructionError") && !replay_err.contains("AlreadyProcessed"),
            "{case_name}: replay did not hit program rejection: {replay_err}"
        );
        let snap_after: Vec<_> = protected.iter().map(|k| s.get_account(&addr(*k))).collect();
        ensure!(snap_before == snap_after, "{case_name}: replay mutated protected state");

        println!(
            "  [{asset_label}] ASQ2 {case_name} OK: CU={cu}/{STRICT_LIMIT} (headroom={}) proof={}B tx={}B replay_unchanged=true",
            1_300_000i64 - cu as i64,
            proof.len(),
            tx_bytes
        );
        payment_cases.push(serde_json::json!({
            "case": case_name,
            "asset": asset_label,
            "operation": if withdrawal { "withdrawal" } else { "transfer" },
            "fee": fee,
            "proof_bytes": proof.len(),
            "signed_cu_limit": STRICT_LIMIT,
            "transaction_cu": cu,
            "headroom_below_1300000": 1_300_000i64 - cu as i64,
            "transaction_bytes": tx_bytes,
            "return_data_bytes": ret_data.len(),
            "return_data_sha256": ret_sha,
            "proof_sha256": proof_sha,
            "replay_unchanged": true
        }));
    }

    // ==================== STEP 5: AS2C CHECKPOINT 1 (POST-SPEND) ====================
    let (ckpt1_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);
    s.expire_blockhash();
    let (ckpt1_cu, _, _) = send_signed_tx(&mut s, &[make_ckpt_ix(ckpt1_key)], &[signer()], STRICT_LIMIT)?;
    ensure!(ckpt1_cu <= STRICT_LIMIT as u64);
    let ckpt1 = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt1_key)).unwrap().data)
        .map_err(|_| anyhow!("ckpt1 decode"))?;
    let ckpt1_lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
        PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data)
            .unwrap()
            .tree
            .root
    });
    ensure!(
        ckpt1.sequence == 1 && ckpt1.global_root == pair_forest_global_root_24(&ckpt1_lane_roots),
        "{asset_label}: checkpoint 1 global_root mismatch"
    );
    println!("  [{asset_label}] AS2C checkpoint 1 OK: CU={ckpt1_cu}/{STRICT_LIMIT}");

    Ok(PoolRunOutput {
        init_cu,
        deposit_cus,
        ckpt0_cu,
        ckpt1_cu,
        payment_cases,
    })
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() >= 5,
        "usage: v2_pin4_lifecycle_matrix <pool.so> <verifier.so> <noop.so> <out.json> [cache_dir]"
    );
    let pool_elf = fs::read(&args[1])?;
    let verifier_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let out_path = &args[4];
    let cache_dir = if args.len() >= 6 {
        Path::new(&args[5]).to_path_buf()
    } else {
        Path::new(out_path)
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .join("v2-pin2-genesis-proof-cache")
    };

    println!("Running V2-PIN-4 end-to-end genesis lifecycle (ZERO pre-seeded pool state)...");
    let sol = run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf, &cache_dir, true, 0x2026_1220_0001)?;
    let spl = run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf, &cache_dir, false, 0x2026_1220_0002)?;

    let peak_as2i = sol.init_cu.max(spl.init_cu);
    let peak_as2d = sol
        .deposit_cus
        .iter()
        .chain(spl.deposit_cus.iter())
        .map(|(_, c)| *c)
        .max()
        .unwrap_or(0);
    let peak_as2c = [sol.ckpt0_cu, sol.ckpt1_cu, spl.ckpt0_cu, spl.ckpt1_cu]
        .into_iter()
        .max()
        .unwrap_or(0);
    let mut all_cases = Vec::new();
    all_cases.extend(spl.payment_cases);
    all_cases.extend(sol.payment_cases);
    let peak_asq2 = all_cases
        .iter()
        .map(|c| c["transaction_cu"].as_u64().unwrap())
        .max()
        .unwrap_or(0);

    ensure!(peak_as2i <= STRICT_LIMIT as u64);
    ensure!(peak_as2d <= STRICT_LIMIT as u64);
    ensure!(peak_as2c <= STRICT_LIMIT as u64);
    ensure!(peak_asq2 <= STRICT_LIMIT as u64);

    println!(
        "GENESIS LIFECYCLE COMPLETE: peak CU AS2I={peak_as2i}, AS2D={peak_as2d}, AS2C={peak_as2c}, ASQ2={peak_asq2} (all <= {STRICT_LIMIT})"
    );
    let summary = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "verifier_elf_sha256": sha_hex(&verifier_elf),
        "preseeded_pool_state": false,
        "signed_cu_limit": STRICT_LIMIT,
        "peak_cu_by_instruction": {
            "AS2I": peak_as2i,
            "AS2D": peak_as2d,
            "AS2C": peak_as2c,
            "ASQ2": peak_asq2
        },
        "sol_lifecycle": {
            "as2i_cu": sol.init_cu,
            "as2d_count": sol.deposit_cus.len(),
            "as2d_peak_cu": sol.deposit_cus.iter().map(|(_, c)| *c).max().unwrap_or(0),
            "as2c_0_cu": sol.ckpt0_cu,
            "as2c_1_cu": sol.ckpt1_cu
        },
        "spl_lifecycle": {
            "as2i_cu": spl.init_cu,
            "as2d_count": spl.deposit_cus.len(),
            "as2d_peak_cu": spl.deposit_cus.iter().map(|(_, c)| *c).max().unwrap_or(0),
            "as2c_0_cu": spl.ckpt0_cu,
            "as2c_1_cu": spl.ckpt1_cu
        },
        "cases": all_cases
    });
    fs::write(out_path, serde_json::to_string_pretty(&summary)? + "\n")?;
    Ok(())
}
