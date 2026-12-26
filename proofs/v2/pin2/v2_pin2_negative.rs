//! Comprehensive signed LiteSVM negative & positive test suite for Aspis V2-PIN-2:
//! covers EVERY ported V1 release check across `AS2I` (initialize), `AS2D` (deposit),
//! `AS2C` (checkpoint), and `ASQ2` Stage-4-before-Stage-5 return-data authentication.
//!
//! Every negative test mutates exactly one condition from a valid signed baseline,
//! expires blockhash before submission, asserts `InstructionError(0, ...)` (never
//! `AlreadyProcessed`), and asserts byte-exact preservation of every protected account.
//!
//! Usage: v2_pin2_negative <aspis_pool.so> <spl_noop.so> <bad_ret_verifier.so> <real_verifier.so> <out.json> [proof_cache_dir]

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_deposit_w24_instruction_with_payload,
    encode_pair_forest_initialize_w24_instruction,
    pool_v1_pair_forest_nullifier_marker_24_address,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::build_withdrawal_trace_24;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24, PaymentPublic24,
    PrivateTransferPublic24, WithdrawalPublic24, CHECKPOINT_ACCOUNT_24_BYTES, PAIR_CAPACITY_24,
    ROOT_PAGE_24_ACCOUNT_BYTES, ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER,
    ROOT_PAGE_24_HEADER_BYTES, ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, encode_digest24_canonical, merkle_node_compress_24,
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
const EXTRA_KEY: Pubkey = Pubkey::new_from_array([0x52; 32]);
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

fn compute_binding_24(req: &PairForestTerminalRequest24, live_seq: u64) -> [u8; 32] {
    let pay_bytes = req.payment.encode().unwrap();
    let ckpt_le = req.checkpoint_sequence.to_le_bytes();
    let live_le = live_seq.to_le_bytes();
    let lane_b = [req.output_lane];
    sha_slices(&[
        b"ASPIS:V2:F5W24:ASR24-BINDING",
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        &lane_b,
        &ckpt_le,
        &live_le,
        &pay_bytes,
    ])
}

fn make_vcheck_data(mode: u8, binding_hash: &[u8; 32], len: usize) -> Vec<u8> {
    let mut v = vec![0u8; len];
    if !v.is_empty() {
        v[0] = mode;
    }
    if v.len() >= 33 {
        v[1..33].copy_from_slice(binding_hash);
    }
    v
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

fn make_svm(pool_elf: &[u8], payer: &Keypair) -> Result<LiteSVM> {
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = STRICT_LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(addr(POOL), pool_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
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

fn send_signed_multi(
    s: &mut LiteSVM,
    signers: &[&Keypair],
    ixs: &[Instruction],
) -> Result<u64, String> {
    s.expire_blockhash();
    let cfg = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(STRICT_LIMIT)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(
        v1::Message::try_compile_with_config(&signers[0].pubkey(), ixs, s.latest_blockhash(), cfg)
            .map_err(|e| format!("{e:?}"))?,
    );
    let tx = VersionedTransaction::try_new(msg, signers).map_err(|e| format!("{e:?}"))?;
    s.send_transaction(tx)
        .map(|r| r.compute_units_consumed)
        .map_err(|e| format!("{e:?}"))
}

fn send_signed(s: &mut LiteSVM, payer: &Keypair, ix: Instruction) -> Result<u64, String> {
    send_signed_multi(s, &[payer], &[ix])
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
        pool_v1_pair_forest_lane_address(&POOL, &master, i as u8)
            .unwrap()
            .0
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
    let data = encode_pair_forest_initialize_w24_instruction(&init)
        .unwrap()
        .to_vec();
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

fn digest(seed: u32) -> Digest24 {
    core::array::from_fn(|i| {
        M31(((seed.wrapping_mul(17).wrapping_add(i as u32 + 3)) % (P - 1)) + 1)
    })
}

struct TestLog {
    rows: Vec<serde_json::Value>,
}
impl TestLog {
    fn new() -> Self {
        Self { rows: Vec::new() }
    }
    fn record_neg_multi(
        &mut self,
        name: &str,
        s: &mut LiteSVM,
        signers: &[&Keypair],
        ixs: &[Instruction],
        protected: &[Pubkey],
    ) -> Result<String> {
        let before: Vec<_> = protected.iter().map(|k| s.get_account(&addr(*k))).collect();
        let res = send_signed_multi(s, signers, ixs);
        ensure!(res.is_err(), "negative test {name} unexpectedly succeeded!");
        let err = res.unwrap_err();
        ensure!(
            err.contains("InstructionError") && !err.contains("AlreadyProcessed"),
            "negative test {name} did not reject inside program (got {err})"
        );
        let after: Vec<_> = protected.iter().map(|k| s.get_account(&addr(*k))).collect();
        ensure!(before == after, "negative test {name} mutated protected account!");
        println!("  PASS neg {name} (program rejected, state_unchanged=true)");
        self.rows.push(serde_json::json!({
            "name": name, "kind": "negative", "passed": true, "state_unchanged": true, "error": err
        }));
        Ok(err)
    }
    fn record_neg(
        &mut self,
        name: &str,
        s: &mut LiteSVM,
        payer: &Keypair,
        ix: Instruction,
        protected: &[Pubkey],
    ) -> Result<()> {
        self.record_neg_multi(name, s, &[payer], &[ix], protected)?;
        Ok(())
    }
    fn record_pos(&mut self, name: &str, cu: u64) {
        assert!(cu <= STRICT_LIMIT as u64, "pos {name} exceeded strict CU limit: {cu}");
        println!("  PASS pos {name} (CU={cu})");
        self.rows.push(serde_json::json!({
            "name": name, "kind": "positive", "passed": true, "cu": cu
        }));
    }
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

fn err_matches_code(err: &str, hex_code: &str, dec_code: u32) -> bool {
    err.contains(hex_code) || err.contains(&format!("Custom({dec_code})")) || err.contains(&dec_code.to_string())
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() >= 6,
        "usage: v2_pin2_negative <aspis_pool.so> <spl_noop.so> <bad_ret_verifier.so> <real_verifier.so> <out.json> [proof_cache_dir]"
    );
    let pool_elf = fs::read(&args[1])?;
    let noop_elf = fs::read(&args[2])?;
    let bad_ret_elf = fs::read(&args[3])?;
    let real_verifier_elf = fs::read(&args[4])?;
    let out_path = &args[5];
    let proof_cache_dir = args.get(6).map(|s| Path::new(s.as_str()));
    let payer = Keypair::new();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let alt_payer = Keypair::new();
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
        let m = decode_pool_v1_pair_forest_master_v1(
            &s.get_account(&addr(sol_master)).unwrap().data,
        )
        .map_err(|e| anyhow!("{e:?}"))?;
        ensure!(m.initialized_lane_mask == 0xFF && !m.has_checkpoint && m.next_checkpoint_sequence == 0);
        for i in 0..8 {
            let l = PairForestLaneState24::decode(
                &s.get_account(&addr(sol_lanes[i])).unwrap().data,
            )
            .map_err(|_| anyhow!("lane decode"))?;
            ensure!(l.lane_id == i as u8 && l.tree.next_leaf_index == 0);
        }
        log.record_pos("as2i_native_ok", cu);
    }

    // Pos 2: SPL AS2I
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(MINT),
            Account {
                lamports: 10_000_000,
                data: mint_data(6, true),
                owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let cu = send_signed(&mut s, &payer, base_spl_init.clone()).map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2i_spl_ok", cu);
    }

    // Pos 3: Native SOL AS2I with prefunded master PDA (anti-griefing)
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(sol_master),
            Account {
                lamports: 1_000,
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let cu = send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2i_native_prefunded_master_ok", cu);
    }

    // Neg AS2I checks (26 single-condition rejections)
    for (name, mutate) in [
        ("as2i_wrong_digest_version", (|ix: &mut Instruction| ix.data[6] = 16) as fn(&mut Instruction)),
        ("as2i_wrong_instruction_version", |ix| ix.data[4] = 2),
        ("as2i_wrong_lane_count", |ix| ix.data[5] = 4),
        ("as2i_nonzero_reserved_byte", |ix| ix.data[7] = 1),
        ("as2i_trailing_data", |ix| ix.data.push(0)),
        ("as2i_zero_deployment_domain", |ix| ix.data[48..80].fill(0)),
        ("as2i_noncanonical_asset_id", |ix| ix.data[40..44].copy_from_slice(&P.to_le_bytes())),
        ("as2i_invalid_verifier_policy", |ix| ix.data[80..112].fill(0)),
        ("as2i_short_accounts", |ix| { ix.accounts.pop(); }),
        ("as2i_trailing_account", |ix| ix.accounts.push(meta(EXTRA_KEY, false, false))),
        ("as2i_wrong_master_pda", |ix| ix.accounts[0] = meta(EXTRA_KEY, false, true)),
        ("as2i_master_not_writable", |ix| ix.accounts[0].is_writable = false),
        ("as2i_wrong_lane_pda", |ix| ix.accounts[3] = meta(EXTRA_KEY, false, true)),
        ("as2i_lane_not_writable", |ix| ix.accounts[3].is_writable = false),
        ("as2i_wrong_native_vault_pda", |ix| ix.accounts[9] = meta(EXTRA_KEY, false, true)),
        ("as2i_wrong_system_program", |ix| ix.accounts[11] = meta(EXTRA_KEY, false, false)),
    ] {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        mutate(&mut ix);
        log.record_neg(name, &mut s, &payer, ix, &sol_init_prot)?;
    }

    // M01 mutant killer: assert exact ProgramError::InvalidArgument from require_unique_accounts
    // (removing require_unique_accounts falls through to InvalidPoolStateAddress/InvalidFreshAccount).
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        let mut ix = base_sol_init.clone();
        ix.accounts[2] = ix.accounts[1].clone();
        let err = log.record_neg_multi("as2i_duplicate_accounts", &mut s, &[&payer], &[ix], &sol_init_prot)?;
        ensure!(
            err.contains("InvalidArgument"),
            "as2i_duplicate_accounts must reject with InvalidArgument from require_unique_accounts, got: {err}"
        );
    }

    // Neg: payer not writable (separate tx fee payer = alt_payer, ix payer readonly)
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            alt_payer.pubkey(),
            Account {
                lamports: 100_000_000_000,
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let mut ix = base_sol_init.clone();
        ix.accounts[10] = meta(payer_pk, true, false);
        log.record_neg_multi("as2i_payer_not_writable", &mut s, &[&alt_payer, &payer], &[ix], &sol_init_prot)?;
    }
    // Neg: payer not signer
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            alt_payer.pubkey(),
            Account {
                lamports: 100_000_000_000,
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let mut ix = base_sol_init.clone();
        ix.accounts[10] = meta(payer_pk, false, true);
        log.record_neg_multi("as2i_payer_not_signer", &mut s, &[&alt_payer], &[ix], &sol_init_prot)?;
    }
    // Neg: re-initialize already initialized pool (fresh blockhash -> program error!)
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        log.record_neg("as2i_reinit_rejected", &mut s, &payer, base_sol_init.clone(), &sol_init_prot)?;
    }
    // Neg: pre-existing program-owned zeroed master below rent floor
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(sol_master),
            Account {
                lamports: 1,
                data: vec![0u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES],
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2i_preexisting_underrent_master", &mut s, &payer, base_sol_init.clone(), &sol_init_prot)?;
    }
    // Neg SPL AS2I checks
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(MINT),
            Account {
                lamports: 10_000_000,
                data: mint_data(6, false),
                owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2i_spl_uninitialized_mint", &mut s, &payer, base_spl_init.clone(), &spl_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(MINT),
            Account {
                lamports: 10_000_000,
                data: mint_data(6, true),
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2i_spl_mint_wrong_owner", &mut s, &payer, base_spl_init.clone(), &spl_init_prot)?;
    }
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(MINT),
            Account {
                lamports: 10_000_000,
                data: mint_data(14, true),
                owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2i_spl_mint_decimals_overflow", &mut s, &payer, base_spl_init.clone(), &spl_init_prot)?;
    }
    for (name, mutate) in [
        ("as2i_spl_wrong_token_program", (|ix: &mut Instruction| ix.accounts[11] = meta(EXTRA_KEY, false, false)) as fn(&mut Instruction)),
        ("as2i_spl_mint_mismatch", |ix| ix.accounts[9] = meta(EXTRA_KEY, false, false)),
        ("as2i_spl_mint_writable", |ix| ix.accounts[9].is_writable = true),
        ("as2i_spl_wrong_vault_pda", |ix| ix.accounts[10] = meta(EXTRA_KEY, false, true)),
    ] {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(MINT),
            Account {
                lamports: 10_000_000,
                data: mint_data(6, true),
                owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let mut ix = base_spl_init.clone();
        mutate(&mut ix);
        log.record_neg(name, &mut s, &payer, ix, &spl_init_prot)?;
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

    // Find a second salt landing in the same SOL lane
    let mut s2_seed = 100u32;
    let salt_same_sol = loop {
        let cand = digest(s2_seed);
        let cm = note_commitment_24(&owner_k, dep_amount, M31(1), &cand);
        if pair_forest_output_lane_24(&cm).unwrap() == lane_sol_id {
            break cand;
        }
        s2_seed += 1;
    };
    let same_page_sol_dep = Instruction {
        data: encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_same_sol, dep_amount)?.to_vec(),
        ..base_sol_dep.clone()
    };

    // Pos 4 & 5: Native SOL Genesis + SamePage deposit
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        let v0 = s.get_account(&addr(sol_vault)).unwrap().lamports;
        let cu1 = send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let v1 = s.get_account(&addr(sol_vault)).unwrap().lamports;
        ensure!(v1 - v0 == u64::from(dep_amount) * 1_000_000);
        log.record_pos("as2d_native_genesis_ok", cu1);

        let cu2 = send_signed(&mut s, &payer, same_page_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let l2 = PairForestLaneState24::decode(&s.get_account(&addr(lane_sol_pk)).unwrap().data).unwrap();
        ensure!(l2.tree.next_leaf_index == 2);
        log.record_pos("as2d_native_same_page_ok", cu2);
    }

    // Pos 6: Native SOL Rollover deposit (127 -> 128)
    let prep_rollover_sol = || -> Result<LiteSVM> {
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
        let l127 = PairForestLaneState24 {
            master: sol_master.to_bytes(),
            lane_id: lane_sol_id,
            bump: lane_bump,
            tree,
        };
        s.set_account(
            addr(lane_sol_pk),
            Account {
                lamports: 100_000_000,
                data: l127.encode().to_vec(),
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        s.set_account(
            addr(page0_sol),
            Account {
                lamports: 100_000_000,
                data: build_root_page_24(lane_sol_pk, 0, 0, &roots),
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        Ok(s)
    };
    let roll_sol_ix = Instruction {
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
    {
        let mut s = prep_rollover_sol()?;
        let cu = send_signed(&mut s, &payer, roll_sol_ix.clone()).map_err(|e| anyhow!("{e}"))?;
        let p1 = s.get_account(&addr(page1_sol)).unwrap().data;
        ensure!(u64::from_le_bytes(p1[40..48].try_into().unwrap()) == 1);
        ensure!(u64::from_le_bytes(p1[48..56].try_into().unwrap()) == 128);
        ensure!(u16::from_le_bytes(p1[56..58].try_into().unwrap()) == 1);
        log.record_pos("as2d_native_rollover_ok", cu);
    }

    // Pos 7 & 8: SPL Genesis + SamePage deposit + SPL negative checks
    let dep_auth = Keypair::new();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let cm_spl = note_commitment_24(&owner_k, dep_amount, M31(77), &salt_2);
    let lane_spl_id = pair_forest_output_lane_24(&cm_spl).unwrap();
    let lane_spl_pk = spl_lanes[usize::from(lane_spl_id)];
    let page0_spl = pool_v1_root_page_address(&POOL, &lane_spl_pk, 0).0;
    let dep_spl_data = encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_2, dep_amount)?.to_vec();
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
    let mut spl_s2 = 200u32;
    let salt_same_spl = loop {
        let cand = digest(spl_s2);
        let cm = note_commitment_24(&owner_k, dep_amount, M31(77), &cand);
        if pair_forest_output_lane_24(&cm).unwrap() == lane_spl_id {
            break cand;
        }
        spl_s2 += 1;
    };
    let spl_dep_same_ix = Instruction {
        program_id: addr(POOL),
        accounts: spl_dep_genesis_ix.accounts[..8].to_vec(),
        data: encode_pair_forest_deposit_w24_instruction(&owner_k, &salt_same_spl, dep_amount)?.to_vec(),
    };
    let prep_spl_pool = |src_tokens: u64| -> Result<LiteSVM> {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.set_account(
            addr(MINT),
            Account {
                lamports: 10_000_000,
                data: mint_data(6, true),
                owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        send_signed(&mut s, &payer, base_spl_init.clone()).map_err(|e| anyhow!("{e}"))?;
        s.set_account(
            addr(SRC_TOKEN),
            Account {
                lamports: 10_000_000,
                data: token_acct_data(MINT, dep_auth_pk, src_tokens),
                owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        Ok(s)
    };
    let spl_dep_prot = [spl_master, lane_spl_pk, page0_spl, spl_vault, SRC_TOKEN];
    {
        let mut s = prep_spl_pool(1_000_000)?;
        let cu1 = send_signed_multi(&mut s, &[&payer, &dep_auth], &[spl_dep_genesis_ix.clone()])
            .map_err(|e| anyhow!("{e}"))?;
        let v_amt = u64::from_le_bytes(s.get_account(&addr(spl_vault)).unwrap().data[64..72].try_into().unwrap());
        ensure!(v_amt == u64::from(dep_amount) * 1_000);
        log.record_pos("as2d_spl_genesis_ok", cu1);

        let cu2 = send_signed_multi(&mut s, &[&payer, &dep_auth], &[spl_dep_same_ix.clone()])
            .map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2d_spl_same_page_ok", cu2);
    }
    // Neg SPL AS2D checks
    {
        let mut s = prep_spl_pool(1_000_000)?;
        s.add_program(addr(LEGACY_SPL_TOKEN_PROGRAM_ID), &noop_elf)
            .map_err(|e| anyhow!("{e:?}"))?;
        log.record_neg_multi(
            "as2d_spl_post_cpi_delta_mismatch",
            &mut s,
            &[&payer, &dep_auth],
            &[spl_dep_genesis_ix.clone()],
            &spl_dep_prot,
        )?;
    }
    {
        let mut s = prep_spl_pool(100)?; // insufficient tokens (< 50_000)
        log.record_neg_multi(
            "as2d_spl_insufficient_tokens",
            &mut s,
            &[&payer, &dep_auth],
            &[spl_dep_genesis_ix.clone()],
            &spl_dep_prot,
        )?;
    }
    {
        let mut s = prep_spl_pool(1_000_000)?;
        let mut ix = spl_dep_genesis_ix.clone();
        ix.accounts[7] = meta(EXTRA_KEY, false, false);
        log.record_neg_multi("as2d_spl_wrong_token_program", &mut s, &[&payer, &dep_auth], &[ix], &spl_dep_prot)?;
    }
    {
        let mut s = prep_spl_pool(1_000_000)?;
        let mut ix = spl_dep_genesis_ix.clone();
        ix.accounts[3] = meta(EXTRA_KEY, false, false);
        log.record_neg_multi("as2d_spl_wrong_mint", &mut s, &[&payer, &dep_auth], &[ix], &spl_dep_prot)?;
    }
    {
        let mut s = prep_spl_pool(1_000_000)?;
        let mut ix = spl_dep_genesis_ix.clone();
        ix.accounts[5] = meta(dep_auth_pk, false, false);
        log.record_neg_multi("as2d_spl_authority_not_signer", &mut s, &[&payer], &[ix], &spl_dep_prot)?;
    }
    {
        let mut s = prep_spl_pool(1_000_000)?;
        s.set_account(
            alt_payer.pubkey(),
            Account {
                lamports: 100_000_000_000,
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let mut ix = spl_dep_genesis_ix.clone();
        ix.accounts[8] = meta(payer_pk, false, true);
        log.record_neg_multi("as2d_spl_genesis_payer_not_signer", &mut s, &[&alt_payer, &dep_auth], &[ix], &spl_dep_prot)?;
    }

    // Neg Native AS2D checks
    let prep_sol_pool = || -> Result<LiteSVM> {
        let mut s = make_svm(&pool_elf, &payer)?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;
        Ok(s)
    };

    // F5 Positive controls: AS2D with optional encrypted-note payload (32B and max 512B, native + SPL)
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.data = encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner_k,
            &salt_1,
            dep_amount,
            &[0xA5u8; 32],
        )?;
        let cu = send_signed(&mut s, &payer, ix).map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2d_native_encrypted_payload_32b_ok", cu);
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        ix.data = encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner_k,
            &salt_1,
            dep_amount,
            &[0x5Au8; POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES],
        )?;
        let cu = send_signed(&mut s, &payer, ix).map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2d_native_encrypted_payload_512b_ok", cu);
    }
    {
        let mut s = prep_spl_pool(1_000_000)?;
        let mut ix = spl_dep_genesis_ix.clone();
        ix.data = encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner_k,
            &salt_2,
            dep_amount,
            &[0xC3u8; POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES],
        )?;
        let cu = send_signed_multi(&mut s, &[&payer, &dep_auth], &[ix]).map_err(|e| anyhow!("{e}"))?;
        log.record_pos("as2d_spl_encrypted_payload_512b_ok", cu);
    }

    for (name, mutate) in [
        ("as2d_wrong_digest_version", (|ix: &mut Instruction| ix.data[6] = 16) as fn(&mut Instruction)),
        ("as2d_trailing_data", |ix| ix.data.push(0)),
        ("as2d_nonzero_reserved_tail", |ix| ix.data[94] = 1),
        ("as2d_payload_length_mismatch_short", |ix| {
            ix.data[92..94].copy_from_slice(&16u16.to_le_bytes());
            ix.data.extend_from_slice(&[0x11u8; 8]);
        }),
        ("as2d_payload_length_mismatch_long", |ix| {
            ix.data[92..94].copy_from_slice(&16u16.to_le_bytes());
            ix.data.extend_from_slice(&[0x11u8; 17]);
        }),
        ("as2d_zero_amount", |ix| ix.data[88..92].copy_from_slice(&0u32.to_le_bytes())),
        ("as2d_noncanonical_owner_key", |ix| ix.data[8..12].copy_from_slice(&P.to_le_bytes())),
        ("as2d_noncanonical_salt", |ix| ix.data[48..52].copy_from_slice(&P.to_le_bytes())),
        ("as2d_master_writable", |ix| ix.accounts[0].is_writable = true),
        ("as2d_lane_not_writable", |ix| ix.accounts[1].is_writable = false),
        ("as2d_wrong_genesis_page_pda", |ix| ix.accounts[2] = meta(EXTRA_KEY, false, true)),
        ("as2d_native_wrong_vault", |ix| ix.accounts[4] = meta(EXTRA_KEY, false, true)),
        ("as2d_native_wrong_system_program", |ix| ix.accounts[5] = meta(EXTRA_KEY, false, false)),
        ("as2d_trailing_account", |ix| ix.accounts.push(meta(EXTRA_KEY, false, false))),
        ("as2d_short_accounts", |ix| { ix.accounts.pop(); }),
        ("as2d_duplicate_accounts", |ix| ix.accounts[4] = ix.accounts[3].clone()),
    ] {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        mutate(&mut ix);
        log.record_neg(name, &mut s, &payer, ix, &sol_dep_prot)?;
    }

    // F5 negative: payload exceeding 512-byte V1 ceiling -> InvalidEncryptedNotePayload (0x4153201b)
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        let bad_len = (POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES + 1) as u16;
        ix.data[92..94].copy_from_slice(&bad_len.to_le_bytes());
        ix.data.extend(vec![0x77u8; usize::from(bad_len)]);
        let err = log.record_neg_multi("as2d_payload_exceeds_512_max", &mut s, &[&payer], &[ix], &sol_dep_prot)?;
        ensure!(
            err.contains("InvalidInstructionData") || err_matches_code(&err, "0x4153201b", 0x4153_201b),
            "as2d_payload_exceeds_512_max unexpected error: {err}"
        );
    }

    // M05 mutant killer: compute the ACTUAL target lane for amount = VALUE_LIMIT and fund payer
    // sufficiently so removing the `amount >= VALUE_LIMIT` check would cause the deposit to SUCCEED!
    // Also assert exact error InvalidDepositAmount (0x41532018).
    {
        let mut s = prep_sol_pool()?;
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
        .unwrap();
        let cm_lim = note_commitment_24(&owner_k, aspis_statement::VALUE_LIMIT, M31(1), &salt_1);
        let lane_lim_id = pair_forest_output_lane_24(&cm_lim).unwrap();
        let lane_lim_pk = sol_lanes[usize::from(lane_lim_id)];
        let page0_lim = pool_v1_root_page_address(&POOL, &lane_lim_pk, 0).0;
        let mut data = dep_sol_data.clone();
        data[88..92].copy_from_slice(&aspis_statement::VALUE_LIMIT.to_le_bytes());
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(sol_master, false, false),
                meta(lane_lim_pk, false, true),
                meta(page0_lim, false, true),
                meta(payer_pk, true, true),
                meta(sol_vault, false, true),
                meta(SYSTEM, false, false),
            ],
            data,
        };
        let prot_lim = [sol_master, lane_lim_pk, page0_lim, sol_vault];
        let err = log.record_neg_multi("as2d_amount_at_value_limit", &mut s, &[&payer], &[ix], &prot_lim)?;
        ensure!(
            err_matches_code(&err, "0x41532018", 0x4153_2018),
            "as2d_amount_at_value_limit must reject with InvalidDepositAmount (0x41532018), got: {err}"
        );
    }
    {
        let mut s = prep_sol_pool()?;
        let mut ix = base_sol_dep.clone();
        let wrong_lane = sol_lanes[usize::from((lane_sol_id + 1) & 7)];
        ix.accounts[1] = meta(wrong_lane, false, true);
        log.record_neg("as2d_wrong_lane_for_commitment", &mut s, &payer, ix, &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut m = s.get_account(&addr(sol_master)).unwrap();
        m.owner = addr(SYSTEM);
        s.set_account(addr(sol_master), m).unwrap();
        log.record_neg("as2d_master_wrong_owner", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    // M14 mutant killer: supply a fake Pool-owned master at EXTRA_KEY PLUS matching fake lane,
    // fake page0, and fake native vault derived from EXTRA_KEY so removing the master PDA seed
    // check in load_deposit_inputs_24 would cause the deposit to SUCCEED!
    // Also assert exact error InvalidPoolStateAddress (0x41532009).
    {
        let mut s = prep_sol_pool()?;
        let m = s.get_account(&addr(sol_master)).unwrap();
        s.set_account(addr(EXTRA_KEY), m).unwrap();
        let (fake_lane, fake_lane_bump) =
            pool_v1_pair_forest_lane_address(&POOL, &EXTRA_KEY, lane_sol_id).unwrap();
        let fake_lane_state = PairForestLaneState24 {
            master: EXTRA_KEY.to_bytes(),
            lane_id: lane_sol_id,
            bump: fake_lane_bump,
            tree: IncrementalMerkleTree24::empty(),
        };
        s.set_account(
            addr(fake_lane),
            Account {
                lamports: 100_000_000,
                data: fake_lane_state.encode().to_vec(),
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let fake_page0 = pool_v1_root_page_address(&POOL, &fake_lane, 0).0;
        let fake_vault = pool_v1_native_vault_address(&POOL, &EXTRA_KEY).0;
        s.set_account(
            addr(fake_vault),
            Account {
                lamports: 100_000_000,
                data: vec![],
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(EXTRA_KEY, false, false),
                meta(fake_lane, false, true),
                meta(fake_page0, false, true),
                meta(payer_pk, true, true),
                meta(fake_vault, false, true),
                meta(SYSTEM, false, false),
            ],
            data: dep_sol_data.clone(),
        };
        let prot_m14 = [sol_master, EXTRA_KEY, fake_lane, fake_page0, fake_vault];
        let err = log.record_neg_multi("as2d_master_wrong_pda", &mut s, &[&payer], &[ix], &prot_m14)?;
        ensure!(
            err_matches_code(&err, "0x41532009", 0x4153_2009),
            "as2d_master_wrong_pda must reject with InvalidPoolStateAddress (0x41532009), got: {err}"
        );
    }
    {
        let mut s = prep_sol_pool()?;
        let mut l = s.get_account(&addr(lane_sol_pk)).unwrap();
        l.owner = addr(SYSTEM);
        s.set_account(addr(lane_sol_pk), l).unwrap();
        log.record_neg("as2d_lane_wrong_owner", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut m = decode_pool_v1_pair_forest_master_v1(&s.get_account(&addr(sol_master)).unwrap().data).unwrap();
        m.initialized_lane_mask &= !(1u8 << lane_sol_id);
        let mut acct = s.get_account(&addr(sol_master)).unwrap();
        acct.data = encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec();
        s.set_account(addr(sol_master), acct).unwrap();
        log.record_neg("as2d_uninitialized_lane_mask", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut lane = PairForestLaneState24::decode(&s.get_account(&addr(lane_sol_pk)).unwrap().data).unwrap();
        lane.tree.next_leaf_index = PAIR_CAPACITY_24;
        let mut acct = s.get_account(&addr(lane_sol_pk)).unwrap();
        acct.data = lane.encode().to_vec();
        s.set_account(addr(lane_sol_pk), acct).unwrap();
        log.record_neg("as2d_tree_full", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        s.set_account(
            addr(page0_sol),
            Account {
                lamports: 1,
                data: vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES],
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2d_genesis_page_underrent_preexisting", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        // Corrupted page filled on same-page deposit (fresh blockhash!)
        let mut s = prep_sol_pool()?;
        send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let mut pdata = s.get_account(&addr(page0_sol)).unwrap().data;
        pdata[56..58].copy_from_slice(&99u16.to_le_bytes());
        s.set_account(
            addr(page0_sol),
            Account {
                lamports: 100_000_000,
                data: pdata,
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2d_same_page_corrupted_filled", &mut s, &payer, same_page_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        // Wrong retained root on same-page deposit
        let mut s = prep_sol_pool()?;
        send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let mut pdata = s.get_account(&addr(page0_sol)).unwrap().data;
        pdata[ROOT_PAGE_24_HEADER_BYTES + 40] ^= 1;
        s.set_account(
            addr(page0_sol),
            Account {
                lamports: 100_000_000,
                data: pdata,
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2d_same_page_wrong_retained_root", &mut s, &payer, same_page_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        // Non-zero unused tail on same-page deposit
        let mut s = prep_sol_pool()?;
        send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let mut pdata = s.get_account(&addr(page0_sol)).unwrap().data;
        let last = pdata.len() - 1;
        pdata[last] = 1;
        s.set_account(
            addr(page0_sol),
            Account {
                lamports: 100_000_000,
                data: pdata,
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2d_same_page_nonzero_unused_tail", &mut s, &payer, same_page_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        let mut s = prep_rollover_sol()?;
        log.record_neg("as2d_rollover_missing_next_page", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        let mut s = prep_rollover_sol()?;
        let mut bad = vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES];
        bad[0] = 0xFF;
        s.set_account(
            addr(page1_sol),
            Account {
                lamports: 100_000_000,
                data: bad,
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2d_rollover_nonzero_next_page", &mut s, &payer, roll_sol_ix.clone(), &sol_dep_prot)?;
    }
    {
        // Native depositor with insufficient lamports (enough for tx fee + page rent, not deposit amount)
        let mut s = prep_sol_pool()?;
        s.set_account(
            payer.pubkey(),
            Account {
                lamports: 40_000_000, // less than page rent (~37M) + 50M deposit
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2d_native_insufficient_funds", &mut s, &payer, base_sol_dep.clone(), &sol_dep_prot)?;
    }
    {
        // R13 mutant killer: payer has enough for deposit (50M) + tx fee, but NOT deposit + RP24 page rent (~36.97M).
        // `plan_native_deposit_transfer_v1` passes pre-creation; `adjust_deposit_transfer_plan_24` must reject
        // with `InsufficientDepositFunds` (0x41532019) BEFORE `settle_deposit_transfer_24` invokes System transfer.
        let mut s = prep_sol_pool()?;
        s.set_account(
            payer.pubkey(),
            Account {
                lamports: 60_000_000, // 50M < 60M < 50M + 36.97M page rent
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let err_r13 = log.record_neg_multi(
            "as2d_r13_native_insufficient_after_page_rent",
            &mut s,
            &[&payer],
            &[base_sol_dep.clone()],
            &sol_dep_prot,
        )?;
        ensure!(
            err_matches_code(&err_r13, "0x41532019", 0x4153_2019),
            "as2d_r13_native_insufficient_after_page_rent must reject with InsufficientDepositFunds (0x41532019), got: {err_r13}"
        );
    }
    {
        let mut s = prep_sol_pool()?;
        s.set_account(
            alt_payer.pubkey(),
            Account {
                lamports: 100_000_000_000,
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let mut ix = base_sol_dep.clone();
        ix.accounts[3] = meta(payer_pk, false, true);
        log.record_neg_multi("as2d_native_payer_not_signer", &mut s, &[&alt_payer], &[ix], &sol_dep_prot)?;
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

    // Pos 9 & 10: Checkpoint 0 + Deposit + Checkpoint 1
    {
        let mut s = prep_sol_pool()?;
        let cu0 = send_signed(&mut s, &payer, make_ckpt_ix(ckpt0)).map_err(|e| anyhow!("{e}"))?;
        let c0 = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0)).unwrap().data).unwrap();
        ensure!(c0.sequence == 0 && c0.lane_sequences == [0; 8]);
        log.record_pos("as2c_checkpoint_0_ok", cu0);

        log.record_neg("as2c_no_progress_rejected", &mut s, &payer, make_ckpt_ix(ckpt1), &ckpt_prot)?;

        send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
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

    // Neg AS2C checks
    for (name, mutate) in [
        ("as2c_wrong_header", (|ix: &mut Instruction| ix.data[6] = 16) as fn(&mut Instruction)),
        ("as2c_trailing_data", |ix| ix.data.push(0)),
        ("as2c_short_accounts", |ix| { ix.accounts.pop(); }),
        ("as2c_trailing_account", |ix| ix.accounts.push(meta(EXTRA_KEY, false, false))),
        ("as2c_swapped_lane_order", |ix| ix.accounts.swap(1, 2)),
        ("as2c_duplicate_lane", |ix| ix.accounts[2] = ix.accounts[1].clone()),
        ("as2c_wrong_system_program", |ix| ix.accounts[11] = meta(EXTRA_KEY, false, false)),
        ("as2c_master_not_writable", |ix| ix.accounts[0].is_writable = false),
        ("as2c_lane_writable", |ix| ix.accounts[1].is_writable = true),
    ] {
        let mut s = prep_sol_pool()?;
        let mut ix = make_ckpt_ix(ckpt0);
        mutate(&mut ix);
        log.record_neg(name, &mut s, &payer, ix, &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        log.record_neg("as2c_wrong_checkpoint_pda", &mut s, &payer, make_ckpt_ix(ckpt1), &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        s.set_account(
            alt_payer.pubkey(),
            Account {
                lamports: 100_000_000_000,
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let mut ix = make_ckpt_ix(ckpt0);
        ix.accounts[10] = meta(payer_pk, true, false);
        log.record_neg_multi("as2c_payer_not_writable", &mut s, &[&alt_payer, &payer], &[ix], &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        s.set_account(
            alt_payer.pubkey(),
            Account {
                lamports: 100_000_000_000,
                data: vec![],
                owner: addr(SYSTEM),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let mut ix = make_ckpt_ix(ckpt0);
        ix.accounts[10] = meta(payer_pk, false, true);
        log.record_neg_multi("as2c_payer_not_signer", &mut s, &[&alt_payer], &[ix], &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut acct = s.get_account(&addr(sol_master)).unwrap();
        acct.owner = addr(SYSTEM);
        s.set_account(addr(sol_master), acct).unwrap();
        log.record_neg("as2c_master_wrong_owner", &mut s, &payer, make_ckpt_ix(ckpt0), &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut m = decode_pool_v1_pair_forest_master_v1(&s.get_account(&addr(sol_master)).unwrap().data).unwrap();
        m.initialized_lane_mask = 0x7F;
        let mut acct = s.get_account(&addr(sol_master)).unwrap();
        acct.data = encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec();
        s.set_account(addr(sol_master), acct).unwrap();
        log.record_neg("as2c_master_incomplete_lane_mask", &mut s, &payer, make_ckpt_ix(ckpt0), &ckpt_prot)?;
    }
    {
        let mut s = prep_sol_pool()?;
        let mut acct = s.get_account(&addr(sol_lanes[0])).unwrap();
        acct.owner = addr(SYSTEM);
        s.set_account(addr(sol_lanes[0]), acct).unwrap();
        log.record_neg("as2c_lane_wrong_owner", &mut s, &payer, make_ckpt_ix(ckpt0), &ckpt_prot)?;
    }
    {
        // Lane regression: master recorded last_checkpoint_lane_sequences[0] = 5 while lane 0 is at 0
        let mut s = prep_sol_pool()?;
        let mut m = decode_pool_v1_pair_forest_master_v1(&s.get_account(&addr(sol_master)).unwrap().data).unwrap();
        m.has_checkpoint = true;
        m.next_checkpoint_sequence = 1;
        m.last_checkpoint_lane_sequences[0] = 5;
        let mut acct = s.get_account(&addr(sol_master)).unwrap();
        acct.data = encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec();
        s.set_account(addr(sol_master), acct).unwrap();
        log.record_neg("as2c_lane_regression_rejected", &mut s, &payer, make_ckpt_ix(ckpt1), &ckpt_prot)?;
    }
    {
        // Checkpoint sequence overflow (u64::MAX) with valid has_checkpoint=true and progress > 0
        let mut s = prep_sol_pool()?;
        send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
        let mut m = decode_pool_v1_pair_forest_master_v1(&s.get_account(&addr(sol_master)).unwrap().data).unwrap();
        m.has_checkpoint = true;
        m.next_checkpoint_sequence = u64::MAX;
        let mut acct = s.get_account(&addr(sol_master)).unwrap();
        acct.data = encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec();
        s.set_account(addr(sol_master), acct).unwrap();
        let ckpt_max = pool_v1_pair_forest_checkpoint_address(&POOL, &sol_master, u64::MAX).0;
        let err_r14 = log.record_neg_multi(
            "as2c_checkpoint_seq_overflow",
            &mut s,
            &[&payer],
            &[make_ckpt_ix(ckpt_max)],
            &ckpt_prot,
        )?;
        ensure!(
            err_matches_code(&err_r14, "0x41532008", 0x4153_2008),
            "as2c_checkpoint_seq_overflow (R14) must reject with ArithmeticOverflow (0x41532008), got: {err_r14}"
        );
    }
    {
        // Already-populated checkpoint PDA rejected
        let mut s = prep_sol_pool()?;
        let mut bad = vec![0u8; CHECKPOINT_ACCOUNT_24_BYTES];
        bad[0] = 1;
        s.set_account(
            addr(ckpt0),
            Account {
                lamports: 100_000_000,
                data: bad,
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2c_checkpoint_reinit_rejected", &mut s, &payer, make_ckpt_ix(ckpt0), &ckpt_prot)?;
    }
    {
        // Pre-existing program-owned zeroed checkpoint below rent floor
        let mut s = prep_sol_pool()?;
        s.set_account(
            addr(ckpt0),
            Account {
                lamports: 1,
                data: vec![0u8; CHECKPOINT_ACCOUNT_24_BYTES],
                owner: addr(POOL),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        log.record_neg("as2c_checkpoint_preexisting_underrent", &mut s, &payer, make_ckpt_ix(ckpt0), &ckpt_prot)?;
    }

    // ==================== 4. ASQ2 STAGE-4-BEFORE-STAGE-5 ORDERING TESTS ====================
    // Prove that when verifier returns empty/invalid return data (noop verifier), ASQ2 rejects
    // with InvalidVerifierReturnData (0x41532011) BEFORE invoking SPL Token custody CPI!
    {
        let mut s = prep_spl_pool(10_000_000)?;
        s.add_program(
            addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            &noop_elf,
        )
        .map_err(|e| anyhow!("{e:?}"))?;
        // Use spl_noop as verifier -> returns Ok(()) with empty return data
        s.add_program(addr(VERIFIER), &noop_elf)
            .map_err(|e| anyhow!("{e:?}"))?;
        // Deposit into SPL pool and create checkpoint 0
        send_signed_multi(&mut s, &[&payer, &dep_auth], &[spl_dep_genesis_ix.clone()])
            .map_err(|e| anyhow!("{e}"))?;
        let ckpt0_spl = pool_v1_pair_forest_checkpoint_address(&POOL, &spl_master, 0).0;
        let mut ckpt_accs = vec![meta(spl_master, false, true)];
        for l in spl_lanes {
            ckpt_accs.push(meta(l, false, false));
        }
        ckpt_accs.push(meta(ckpt0_spl, false, true));
        ckpt_accs.push(meta(payer_pk, true, true));
        ckpt_accs.push(meta(SYSTEM, false, false));
        send_signed(
            &mut s,
            &payer,
            Instruction {
                program_id: addr(POOL),
                accounts: ckpt_accs,
                data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
            },
        )
        .map_err(|e| anyhow!("{e}"))?;

        let ckpt = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0_spl)).unwrap().data).unwrap();
        // Set up registry + vcheck + proof + dest/payout token accounts
        let loader = solana_program::bpf_loader_upgradeable::id();
        let (reg_key, reg_bump) =
            aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &spl_master);
        let (ent_key, ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
            &REGISTRY,
            &spl_master,
            &PROFILE,
            &RELEASE,
        );
        let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
        let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);
        let reg_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
            bump: reg_bump,
            programdata_bump: reg_pd_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: spl_master.to_bytes(),
            authority: [0; 32],
            policy_binding: POLICY,
            generation: 1,
            minimum_activation_delay_slots: 1,
            registry_program: REGISTRY.to_bytes(),
            loader_program: loader.to_bytes(),
            programdata_address: reg_pd.to_bytes(),
            executable_hash: [0xa5; 32],
        })
        .unwrap();
        let ent_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
            bump: ent_bump,
            programdata_bump: ver_pd_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: spl_master.to_bytes(),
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
        .unwrap();
        s.set_account(addr(reg_key), Account { lamports: 10_000_000, data: reg_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(ent_key), Account { lamports: 10_000_000, data: ent_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(VCHECK), Account { lamports: 50_000_000, data: vec![0u8; 1768], owner: addr(VERIFIER), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(PROOF_KEY), Account { lamports: 50_000_000, data: vec![0u8; 66_220], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(DEST), Account { lamports: 10_000_000, data: token_acct_data(MINT, payer_pk, 0), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(PAYOUT), Account { lamports: 10_000_000, data: token_acct_data(MINT, payer_pk, 0), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();

        // Pick a nullifier landing in `lane_spl_id` (which already has initialized page 0)
        let mut nf_seed = 900u32;
        let nullifier = loop {
            let nk = digest(nf_seed);
            let sl = digest(nf_seed + 1);
            let nf = derive_nullifier_24(&nk, &sl);
            if pair_forest_output_lane_24(&nf).unwrap() == lane_spl_id {
                break nf;
            }
            nf_seed += 2;
        };
        let nf_bytes = encode_digest24_canonical(&nullifier);
        let (marker_key, _marker_seed) =
            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &spl_master, &nf_bytes)
                .map_err(|e| anyhow!("{e:?}"))?;
        let (_, page0_bump) = pool_v1_root_page_address(&POOL, &lane_spl_pk, 0);
        let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &spl_master);
        let (_, vault_bump) = pool_v1_vault_token_account_address(&POOL, &spl_master);
        let (carrier_data, delivery_digest) = make_carrier_payload(true);
        let chg_cm = note_commitment_24(&derive_owner_key_24(&digest(42)), 10, M31(77), &digest(43));
        let req = PairForestTerminalRequest24 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool: POOL.to_bytes(),
            output_lane: lane_spl_id,
            checkpoint_sequence: 0,
            payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
                pool: spl_master.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: ckpt.global_root,
                nullifier,
                asset_id: M31(77),
                amount: 10,
                destination_token_account: DEST.to_bytes(),
                change_commitment: chg_cm,
                fee_amount: 5,
                fee_payout_token_account: PAYOUT.to_bytes(),
                delivery_digest,
            }),
        };
        let mut ix_data = req.encode().unwrap().to_vec();
        ix_data.extend_from_slice(&[page0_bump, 0, vault_auth_bump, vault_bump]);
        let pool_ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(spl_master, false, false),
                meta(ckpt0_spl, false, false),
                meta(lane_spl_pk, false, true),
                meta(page0_spl, false, true),
                meta(marker_key, false, true),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
                meta(reg_key, false, false),
                meta(ent_key, false, false),
                meta(VERIFIER, false, false),
                meta(PROOF_KEY, false, false),
                meta(MINT, false, false),
                meta(spl_vault, false, true),
                meta(DEST, false, true),
                meta(auth_key, false, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(PAYOUT, false, true),
                meta(VCHECK, false, false),
                meta(solana_program::sysvar::instructions::ID, false, false),
            ],
            data: ix_data.clone(),
        };
        let carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: carrier_data,
        };
        let prot = [spl_master, ckpt0_spl, lane_spl_pk, page0_spl, marker_key, spl_vault, DEST, PAYOUT];

        // 4a. Empty return data (spl_noop.so) rejects before SPL Token custody CPI
        let err = log.record_neg_multi(
            "asq2_bad_return_data_before_spl_custody_cpi",
            &mut s,
            &[&payer],
            &[carrier_ix.clone(), pool_ix.clone()],
            &prot,
        )?;
        ensure!(
            err_matches_code(&err, "0x4153202d", 0x4153_202d),
            "expected InvalidVerifierReturnData (0x4153202d), got {err}"
        );
        ensure!(
            err.contains(&format!("{} invoke [2]", VERIFIER)),
            "expected verifier CPI to execute before return-data check! logs: {err}"
        );
        ensure!(
            !err.contains("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA invoke"),
            "SPL Token custody CPI ran before return-data check! logs: {err}"
        );

        // 4b. M12 mutant killer: verifier stub returns NON-EMPTY malformed return data ([0xEE; 888])
        // from VERIFIER so invoke_for_return_data_v1 succeeds and Stage 4 verify_return_data_w24
        // MUST reject BEFORE Stage 5 settle_custody_w24 (zero Tokenkeg CPI in logs).
        s.add_program(addr(VERIFIER), &bad_ret_elf)
            .map_err(|e| anyhow!("{e:?}"))?;
        let err_m12 = log.record_neg_multi(
            "asq2_nonempty_bad_return_data_before_spl_custody_cpi",
            &mut s,
            &[&payer],
            &[carrier_ix.clone(), pool_ix.clone()],
            &prot,
        )?;
        ensure!(
            err_matches_code(&err_m12, "0x4153202d", 0x4153_202d),
            "M12 test expected InvalidVerifierReturnData (0x4153202d), got {err_m12}"
        );
        ensure!(
            err_m12.contains(&format!("{} invoke [2]", VERIFIER)),
            "M12 test expected verifier stub CPI to execute! logs: {err_m12}"
        );
        ensure!(
            !err_m12.contains("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA invoke"),
            "M12 FAILED: SPL Token custody CPI ran before verify_return_data_w24! logs: {err_m12}"
        );

        // 4c. F2 negative test 1: policy loader mismatch (BPFLoader2 vs IMMUTABLE_DEPLOYMENT requiring BPFLoaderUpgradeable)
        // Must reject with InvalidVerifierProgramAccount (0x41532027) BEFORE verifier CPI executes.
        s.add_program_with_loader(
            addr(VERIFIER),
            &bad_ret_elf,
            addr(solana_program::bpf_loader::id()),
        )
        .map_err(|e| anyhow!("{e:?}"))?;
        let err_f2_pol = log.record_neg_multi(
            "asq2_f2_verifier_policy_loader_mismatch",
            &mut s,
            &[&payer],
            &[carrier_ix.clone(), pool_ix.clone()],
            &prot,
        )?;
        ensure!(
            err_matches_code(&err_f2_pol, "0x41532027", 0x4153_2027),
            "F2 policy loader mismatch expected InvalidVerifierProgramAccount (0x41532027), got {err_f2_pol}"
        );
        ensure!(
            !err_f2_pol.contains(&format!("{} invoke [2]", VERIFIER)),
            "F2 policy loader mismatch must reject before invoking verifier! logs: {err_f2_pol}"
        );

        // 4d. F2 negative test 2: unsupported loader owner under V1 non-immutable policy (expected_verifier_loader = None)
        // Specifically exercises `supported_verifier_loader_24(verifier_acct.owner)`.
        {
            let mut s_v1 = prep_spl_pool(10_000_000)?;
            s_v1.add_program(
                addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
                &noop_elf,
            )
            .map_err(|e| anyhow!("{e:?}"))?;
            // Set master policy flags = IMMUTABLE_REGISTRY only (IMMUTABLE_DEPLOYMENT clear -> V1 registry, expected_verifier_loader = None)
            let mut m = decode_pool_v1_pair_forest_master_v1(
                &s_v1.get_account(&addr(spl_master)).unwrap().data,
            )
            .unwrap();
            m.verifier_policy.flags = POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY;
            let mut m_acct = s_v1.get_account(&addr(spl_master)).unwrap();
            m_acct.data = encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec();
            s_v1.set_account(addr(spl_master), m_acct).unwrap();

            send_signed_multi(&mut s_v1, &[&payer, &dep_auth], &[spl_dep_genesis_ix.clone()])
                .map_err(|e| anyhow!("{e}"))?;
            let mut ckpt_accs_v1 = vec![meta(spl_master, false, true)];
            for l in spl_lanes {
                ckpt_accs_v1.push(meta(l, false, false));
            }
            ckpt_accs_v1.extend([
                meta(ckpt0_spl, false, true),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ]);
            send_signed(
                &mut s_v1,
                &payer,
                Instruction {
                    program_id: addr(POOL),
                    accounts: ckpt_accs_v1,
                    data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
                },
            )
            .map_err(|e| anyhow!("{e}"))?;

            let (reg1_key, reg1_bump) =
                aspis_pool::registry::pool_v1_verifier_registry_address(&REGISTRY, &spl_master);
            let (ent1_key, ent1_bump) = aspis_pool::registry::pool_v1_verifier_entry_address(
                &REGISTRY,
                &spl_master,
                &PROFILE,
                &RELEASE,
            );
            let reg1_bytes = encode_verifier_registry_v1(&VerifierRegistryV1 {
                bump: reg1_bump,
                flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
                pool: spl_master.to_bytes(),
                authority: [0; 32],
                policy_binding: POLICY,
                generation: 1,
                minimum_activation_delay_slots: 1,
            })
            .unwrap();
            let ent1_bytes = encode_verifier_registry_entry_v1(&VerifierRegistryEntryV1 {
                bump: ent1_bump,
                status: VerifierEntryStatusV1::Active,
                statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                pool: spl_master.to_bytes(),
                verifier_program: VERIFIER.to_bytes(),
                profile_binding: PROFILE,
                release_binding: RELEASE,
                activation_slot: 0,
                retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
                policy_binding: POLICY,
            })
            .unwrap();
            s_v1.set_account(addr(reg1_key), Account { lamports: 10_000_000, data: reg1_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
            s_v1.set_account(addr(ent1_key), Account { lamports: 10_000_000, data: ent1_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
            // Executable VERIFIER account owned by unsupported BPFLoader1 (bpf_loader_deprecated)
            s_v1.add_program_with_loader(
                addr(VERIFIER),
                &bad_ret_elf,
                addr(solana_program::bpf_loader_deprecated::id()),
            )
            .map_err(|e| anyhow!("{e:?}"))?;
            s_v1.set_account(addr(VCHECK), Account { lamports: 50_000_000, data: vec![0u8; 1768], owner: addr(VERIFIER), executable: false, rent_epoch: 0 }).unwrap();
            s_v1.set_account(addr(PROOF_KEY), Account { lamports: 50_000_000, data: vec![0u8; 66_220], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
            s_v1.set_account(addr(DEST), Account { lamports: 10_000_000, data: token_acct_data(MINT, payer_pk, 0), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
            s_v1.set_account(addr(PAYOUT), Account { lamports: 10_000_000, data: token_acct_data(MINT, payer_pk, 0), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();

            let mut ix_v1 = pool_ix.clone();
            ix_v1.accounts[7] = meta(reg1_key, false, false);
            ix_v1.accounts[8] = meta(ent1_key, false, false);
            let err_f2_ldr = log.record_neg_multi(
                "asq2_f2_verifier_unsupported_loader",
                &mut s_v1,
                &[&payer],
                &[carrier_ix.clone(), ix_v1],
                &prot,
            )?;
            ensure!(
                err_matches_code(&err_f2_ldr, "0x41532027", 0x4153_2027),
                "F2 unsupported loader expected InvalidVerifierProgramAccount (0x41532027), got {err_f2_ldr}"
            );
        }

        // 4e. F4 negative tests: zero-fee private transfer with non-zero unused vault bump hints
        // Must reject with InvalidInstructionData (matching V1 pair_forest.rs:2602).
        s.add_program(addr(VERIFIER), &bad_ret_elf)
            .map_err(|e| anyhow!("{e:?}"))?;
        let (tr_carrier_data, tr_delivery_digest) = make_carrier_payload(false);
        let rec_cm = note_commitment_24(&derive_owner_key_24(&digest(44)), 5, M31(77), &digest(45));
        let tr_req = PairForestTerminalRequest24 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool: POOL.to_bytes(),
            output_lane: lane_spl_id,
            checkpoint_sequence: 0,
            payment: PaymentPublic24::PrivateTransfer(PrivateTransferPublic24 {
                pool: spl_master.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: ckpt.global_root,
                nullifier,
                asset_id: M31(77),
                recipient_commitment: rec_cm,
                change_commitment: chg_cm,
                fee_amount: 0,
                fee_payout_token_account: [0u8; 32],
                delivery_digest: tr_delivery_digest,
            }),
        };
        let tr_carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: tr_carrier_data,
        };
        let tr_accounts = vec![
            meta(spl_master, false, false),
            meta(ckpt0_spl, false, false),
            meta(lane_spl_pk, false, true),
            meta(page0_spl, false, true),
            meta(marker_key, false, true),
            meta(payer_pk, true, true),
            meta(SYSTEM, false, false),
            meta(reg_key, false, false),
            meta(ent_key, false, false),
            meta(VERIFIER, false, false),
            meta(PROOF_KEY, false, false),
            meta(VCHECK, false, false),
            meta(solana_program::sysvar::instructions::ID, false, false),
        ];
        for (name, hints) in [
            ("asq2_f4_zero_fee_transfer_nonzero_vault_auth_hint", [page0_bump, 0u8, 0xAA, 0u8]),
            ("asq2_f4_zero_fee_transfer_nonzero_vault_hint", [page0_bump, 0u8, 0u8, 0xBB]),
        ] {
            let mut tr_data = tr_req.encode().unwrap().to_vec();
            tr_data.extend_from_slice(&hints);
            let tr_ix = Instruction {
                program_id: addr(POOL),
                accounts: tr_accounts.clone(),
                data: tr_data,
            };
            let err_f4 = log.record_neg_multi(
                name,
                &mut s,
                &[&payer],
                &[tr_carrier_ix.clone(), tr_ix],
                &prot,
            )?;
            ensure!(
                err_f4.contains("InvalidInstructionData"),
                "{name} expected InvalidInstructionData, got {err_f4}"
            );
        }
    }

    // ==================== 5. F1 CRITICAL REGRESSION: REFEREE DOUBLE-SPEND EXPLOIT BLOCKED ====================
    // Reproduce the exact referee double-spend scenario from genesis (attacker 1,000 units + victim 1,000 units),
    // verify Spend #1 succeeds with the real verifier (86bd5702...) and deterministic B1 `create_with_seed` marker,
    // and verify that replaying the exact same note/nullifier with:
    //   (a) the same B1 marker -> NullifierAlreadyConsumed (0x41532026)
    //   (b) distinct off-curve PDA bumps (255, 254, 252, ...) -> InvalidNullifierMarkerAddress (0x41532024)
    //   (c) old 5-byte hint layout -> InvalidInstructionData
    // all fail with vault, destination, lane, and page state completely unchanged!
    {
        let mut s = make_svm(&pool_elf, &payer)?;
        s.add_program(
            addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            &noop_elf,
        )
        .map_err(|e| anyhow!("{e:?}"))?;
        s.add_program(addr(VERIFIER), &real_verifier_elf)
            .map_err(|e| anyhow!("{e:?}"))?;
        send_signed(&mut s, &payer, base_sol_init.clone()).map_err(|e| anyhow!("{e}"))?;

        let loader = solana_program::bpf_loader_upgradeable::id();
        let (reg_key, reg_bump) =
            aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &sol_master);
        let (ent_key, ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
            &REGISTRY,
            &sol_master,
            &PROFILE,
            &RELEASE,
        );
        let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
        let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);
        let reg_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
            bump: reg_bump,
            programdata_bump: reg_pd_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: sol_master.to_bytes(),
            authority: [0; 32],
            policy_binding: POLICY,
            generation: 1,
            minimum_activation_delay_slots: 1,
            registry_program: REGISTRY.to_bytes(),
            loader_program: loader.to_bytes(),
            programdata_address: reg_pd.to_bytes(),
            executable_hash: [0xa5; 32],
        })
        .unwrap();
        let ent_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
            bump: ent_bump,
            programdata_bump: ver_pd_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: sol_master.to_bytes(),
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
        .unwrap();
        s.set_account(addr(reg_key), Account { lamports: 10_000_000, data: reg_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(ent_key), Account { lamports: 10_000_000, data: ent_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(VCHECK), Account { lamports: 50_000_000, data: vec![0u8; 1768], owner: addr(VERIFIER), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(DEST), Account { lamports: 10_000_000, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
        s.set_account(addr(PAYOUT), Account { lamports: 10_000_000, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();

        let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();
        let do_sol_dep = |s: &mut LiteSVM, leaves: &mut [Vec<Digest24>; 8], ok: Digest24, sl: Digest24, val: u32| -> Result<(u8, u64, PairLeafWitness24)> {
            let cm = note_commitment_24(&ok, val, M31(1), &sl);
            let lid = pair_forest_output_lane_24(&cm).unwrap();
            let lpk = sol_lanes[usize::from(lid)];
            let p0 = pool_v1_root_page_address(&POOL, &lpk, 0).0;
            let ix = Instruction {
                program_id: addr(POOL),
                accounts: vec![
                    meta(sol_master, false, false),
                    meta(lpk, false, true),
                    meta(p0, false, true),
                    meta(payer_pk, true, true),
                    meta(sol_vault, false, true),
                    meta(SYSTEM, false, false),
                ],
                data: encode_pair_forest_deposit_w24_instruction(&ok, &sl, val)?.to_vec(),
            };
            send_signed(s, &payer, ix).map_err(|e| anyhow!("{e}"))?;
            let pl = PairLeafWitness24::single_output(cm).unwrap();
            let idx = leaves[usize::from(lid)].len() as u64;
            leaves[usize::from(lid)].push(pl.leaf_digest());
            Ok((lid, idx, pl))
        };

        // Attacker deposits 1,000 units; Victim deposits 1,000 units; populate remaining lanes with 1 unit
        let atk_nk = digest(100);
        let atk_ok = derive_owner_key_24(&atk_nk);
        let atk_salt = digest(101);
        let (atk_lane, atk_idx, atk_pl) = do_sol_dep(&mut s, &mut lane_leaves, atk_ok, atk_salt, 1_000)?;
        let _ = do_sol_dep(&mut s, &mut lane_leaves, derive_owner_key_24(&digest(200)), digest(201), 1_000)?;
        let mut fill_seed = 300u32;
        for target_lane in 0..8usize {
            if lane_leaves[target_lane].is_empty() {
                loop {
                    let ok = derive_owner_key_24(&digest(fill_seed));
                    let sl = digest(fill_seed + 1);
                    fill_seed += 2;
                    let cm = note_commitment_24(&ok, 1, M31(1), &sl);
                    if usize::from(pair_forest_output_lane_24(&cm).unwrap()) == target_lane {
                        do_sol_dep(&mut s, &mut lane_leaves, ok, sl, 1)?;
                        break;
                    }
                }
            }
        }
        send_signed(&mut s, &payer, make_ckpt_ix(ckpt0)).map_err(|e| anyhow!("{e}"))?;
        let ckpt0_state = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0)).unwrap().data).unwrap();
        let ckpt0_roots: [Digest24; 8] = core::array::from_fn(|i| {
            PairForestLaneState24::decode(&s.get_account(&addr(sol_lanes[i])).unwrap().data)
                .unwrap()
                .tree
                .root
        });

        let nullifier = derive_nullifier_24(&atk_nk, &atk_salt);
        let nf_bytes = encode_digest24_canonical(&nullifier);
        let (b1_marker, _) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &sol_master, &nf_bytes)
            .map_err(|e| anyhow!("{e:?}"))?;
        let output_lane = pair_forest_output_lane_24(&nullifier).unwrap();
        let lane_key = sol_lanes[usize::from(output_lane)];
        let (page_key, page_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
        let (_, vault_bump) = pool_v1_native_vault_address(&POOL, &sol_master);
        let mem_sibs = compute_lane_merkle_siblings(&lane_leaves[usize::from(atk_lane)], atk_idx as usize, ckpt0_roots[usize::from(atk_lane)])?;
        let super_sibs = compute_super_root_siblings(&ckpt0_roots, usize::from(atk_lane));

        // Prove Spend #1 (cached if proof_cache_dir supplied)
        let live_lane = PairForestLaneState24::decode(&s.get_account(&addr(lane_key)).unwrap().data).unwrap();
        let snapshot = PairLiveSnapshot24 {
            pool: sol_master.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: live_lane.tree.next_leaf_index,
            next_pair_index: live_lane.tree.next_leaf_index,
            current_root: live_lane.tree.root,
            frontier: live_lane.tree.frontier,
        };
        let input_w = PairInputNoteWitness24 {
            nullifier_key: atk_nk,
            value: 1_000,
            salt: atk_salt,
            pair_leaf: atk_pl,
            selected_second: false,
            membership_siblings: mem_sibs,
            membership_index: atk_idx as u32,
            input_lane: atk_lane,
            super_root_siblings: super_sibs,
        };
        let chg_w = OutputNoteWitness24 {
            owner_key: digest(500),
            value: 1_000 - 400 - 37,
            salt: digest(501),
        };
        let (carrier_data, delivery_digest) = make_carrier_payload(true);
        let pub_w = WithdrawalPublic24 {
            pool: sol_master.to_bytes(),
            deployment_domain: DOMAIN,
            anchor_sequence: 0,
            anchor_root: ckpt0_state.global_root,
            nullifier,
            asset_id: M31(1),
            amount: 400,
            destination_token_account: DEST.to_bytes(),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, M31(1), &chg_w.salt),
            fee_amount: 37,
            fee_payout_token_account: PAYOUT.to_bytes(),
            delivery_digest,
        };
        let (trace, stmt) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 0)
            .map_err(|_| anyhow!("wtrace"))?;
        let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
        let proof = if let Some(dir) = proof_cache_dir {
            fs::create_dir_all(dir)?;
            let cp = dir.join(format!("f1-neg-{}.bin", &stmt_sha[..16]));
            if cp.exists() {
                fs::read(&cp)?
            } else {
                let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])
                    .map_err(|e| anyhow!("prove f1: {e:?}"))?;
                fs::write(&cp, &p)?;
                p
            }
        } else {
            let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])
                .map_err(|e| anyhow!("prove f1: {e:?}"))?;
            p
        };
        f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH))
            .map_err(|e| anyhow!("verify f1: {e:?}"))?;

        let mut proof_acct = Vec::with_capacity(848 + proof.len());
        proof_acct.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
        proof_acct.extend_from_slice(&proof);
        s.set_account(addr(PROOF_KEY), Account { lamports: 500_000_000, data: proof_acct, owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();

        let req1 = PairForestTerminalRequest24 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool: POOL.to_bytes(),
            output_lane,
            checkpoint_sequence: 0,
            payment: stmt.payment,
        };
        let build_f1_ix = |marker_pk: Pubkey, hints: &[u8]| -> Instruction {
            let mut ix_data = req1.encode().unwrap().to_vec();
            ix_data.extend_from_slice(hints);
            Instruction {
                program_id: addr(POOL),
                accounts: vec![
                    meta(sol_master, false, false),
                    meta(ckpt0, false, false),
                    meta(lane_key, false, true),
                    meta(page_key, false, true),
                    meta(marker_pk, false, true),
                    meta(payer_pk, true, true),
                    meta(SYSTEM, false, false),
                    meta(reg_key, false, false),
                    meta(ent_key, false, false),
                    meta(VERIFIER, false, false),
                    meta(PROOF_KEY, false, false),
                    meta(sol_vault, false, true),
                    meta(DEST, false, true),
                    meta(PAYOUT, false, true),
                    meta(VCHECK, false, false),
                    meta(solana_program::sysvar::instructions::ID, false, false),
                ],
                data: ix_data,
            }
        };
        let carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: carrier_data,
        };
        let f1_prot = [sol_master, ckpt0, lane_key, page_key, b1_marker, sol_vault, DEST, PAYOUT];

        // Lane & checkpoint_sequence negative checks against real pinned verifier (86bd5702...)
        // before Spend #1 consumes the nullifier.
        {
            let bad_lane = (output_lane + 1) & 7;
            let build_adapter_ix = |r: &PairForestTerminalRequest24| -> Instruction {
                Instruction {
                    program_id: addr(VERIFIER),
                    accounts: vec![
                        meta(PROOF_KEY, false, false),
                        meta(sol_master, false, false),
                        meta(ckpt0, false, false),
                        meta(lane_key, false, false),
                        meta(reg_key, false, false),
                        meta(ent_key, false, false),
                        meta(VCHECK, false, false),
                    ],
                    data: r.encode().unwrap().to_vec(),
                }
            };

            // Direct real verifier adapter: wrong output_lane -> InvalidInstructionData (`r1_pool_adapter_w24::process_w24`)
            let mut req_bad_lane = req1;
            req_bad_lane.output_lane = bad_lane;
            let err_al1 = log.record_neg_multi(
                "adapter_l01_wrong_output_lane",
                &mut s,
                &[&payer],
                &[build_adapter_ix(&req_bad_lane)],
                &f1_prot,
            )?;
            ensure!(
                err_al1.contains("InvalidInstructionData"),
                "adapter_l01_wrong_output_lane expected InvalidInstructionData, got: {err_al1}"
            );

            // Direct real verifier adapter: wrong req.checkpoint_sequence != anchor_sequence -> InvalidInstructionData
            let mut req_bad_ckpt = req1;
            req_bad_ckpt.checkpoint_sequence = 1;
            let err_al2 = log.record_neg_multi(
                "adapter_l02_wrong_checkpoint_sequence",
                &mut s,
                &[&payer],
                &[build_adapter_ix(&req_bad_ckpt)],
                &f1_prot,
            )?;
            ensure!(
                err_al2.contains("InvalidInstructionData"),
                "adapter_l02_wrong_checkpoint_sequence expected InvalidInstructionData, got: {err_al2}"
            );

            // Direct real verifier adapter: both checkpoint_sequence and anchor_sequence shifted to 1 (!= ckpt.sequence 0) -> InvalidAccountData
            let mut req_bad_both = req1;
            req_bad_both.checkpoint_sequence = 1;
            if let PaymentPublic24::Withdrawal(ref mut w) = req_bad_both.payment {
                w.anchor_sequence = 1;
            }
            let err_al3 = log.record_neg_multi(
                "adapter_l03_wrong_ckpt_and_anchor_sequence",
                &mut s,
                &[&payer],
                &[build_adapter_ix(&req_bad_both)],
                &f1_prot,
            )?;
            ensure!(
                err_al3.contains("InvalidAccountData"),
                "adapter_l03_wrong_ckpt_and_anchor_sequence expected InvalidAccountData, got: {err_al3}"
            );
        }

        // Positive control: Spend #1 with deterministic B1 marker succeeds (< 1,300,000 CU)
        let cu1 = send_signed_multi(
            &mut s,
            &[&payer],
            &[carrier_ix.clone(), build_f1_ix(b1_marker, &[page_bump, 0, 0, vault_bump])],
        )
        .map_err(|e| anyhow!("F1 Spend #1 failed: {e}"))?;
        log.record_pos("asq2_f1_first_spend_b1_marker_ok", cu1);

        // Enumerate the referee's old PDA off-curve bumps (255, 254, 252, ...) for the SAME nullifier
        let mut old_pda_bumps: Vec<(u8, Pubkey)> = Vec::new();
        for b in (0..=255u8).rev() {
            if let Ok(pk) = Pubkey::create_program_address(
                &[
                    b"pair_nullifier24",
                    sol_master.as_ref(),
                    &nf_bytes[..32],
                    &nf_bytes[32..40],
                    &[b],
                ],
                &POOL,
            ) {
                old_pda_bumps.push((b, pk));
                if old_pda_bumps.len() == 3 {
                    break;
                }
            }
        }
        ensure!(old_pda_bumps.len() == 3, "need 3 off-curve PDA bumps for F1 negative test");

        // Negative F1a: replay exact same nullifier against the B1 marker -> NullifierAlreadyConsumed (0x41532026)
        let err_rep = log.record_neg_multi(
            "asq2_f1_replay_same_b1_marker",
            &mut s,
            &[&payer],
            &[carrier_ix.clone(), build_f1_ix(b1_marker, &[page_bump, 0, 0, vault_bump])],
            &f1_prot,
        )?;
        ensure!(
            err_matches_code(&err_rep, "0x41532026", 0x4153_2026),
            "expected NullifierAlreadyConsumed (0x41532026), got {err_rep}"
        );

        // Negative F1b..d: referee's exact alternate-bump exploit (old PDA bumps #0, #1, #2) -> InvalidNullifierMarkerAddress (0x41532024)
        for (idx, &(b, alt_marker)) in old_pda_bumps.iter().enumerate() {
            let tname = format!("asq2_f1_second_spend_pda_bump_{b}_idx{idx}");
            let prot_b = [sol_master, ckpt0, lane_key, page_key, b1_marker, alt_marker, sol_vault, DEST, PAYOUT];
            let err_b = log.record_neg_multi(
                &tname,
                &mut s,
                &[&payer],
                &[carrier_ix.clone(), build_f1_ix(alt_marker, &[page_bump, 0, 0, vault_bump])],
                &prot_b,
            )?;
            ensure!(
                err_matches_code(&err_b, "0x41532024", 0x4153_2024),
                "{tname} expected InvalidNullifierMarkerAddress (0x41532024), got {err_b}"
            );
        }

        // Negative F1e: old 5-byte bump hint layout carrying marker_bump -> InvalidInstructionData
        let (b1_old, alt_pk1) = old_pda_bumps[1];
        let err_5b = log.record_neg_multi(
            "asq2_f1_old_5byte_marker_bump_hint_rejected",
            &mut s,
            &[&payer],
            &[carrier_ix, build_f1_ix(alt_pk1, &[page_bump, 0, b1_old, 0, vault_bump])],
            &f1_prot,
        )?;
        ensure!(
            err_5b.contains("InvalidInstructionData"),
            "expected InvalidInstructionData for 5-byte old hint layout, got {err_5b}"
        );
    }

    // ==================== 6. REFEREE-PIN2-B FINDING G1: ASQ2 SINGLE-CHECK MUTANT KILLERS ====================
    // Covers R02 (binding_hash), R03 (ret_prog), R04 (ASC8 delivery carrier & sysvar),
    // R05 (unused next_page_bump), R06 (SPL post-CPI withdrawal delta), R07 (native vault rent floor,
    // including 0-lamport closure drain), R08 (vcheck owner/len/writable/signer),
    // R09 (pre-existing Pool-owned marker rent exemption), R10 (checkpoint PDA check),
    // and R15 (ASQ2 global require_unique_accounts).
    // Uses `bad_ret_verifier.so` mode 3 (valid ASR24V01 + exact binding_hash) as the passing baseline
    // so removing any single pre-CPI check lets the mutated Pool accept and settle the transaction.
    {
        let loader = solana_program::bpf_loader_upgradeable::id();
        let ckpt0_spl = pool_v1_pair_forest_checkpoint_address(&POOL, &spl_master, 0).0;
        let (reg_spl, reg_spl_bump) =
            aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &spl_master);
        let (ent_spl, ent_spl_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
            &REGISTRY,
            &spl_master,
            &PROFILE,
            &RELEASE,
        );
        let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
        let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);
        let reg_spl_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
            bump: reg_spl_bump,
            programdata_bump: reg_pd_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: spl_master.to_bytes(),
            authority: [0; 32],
            policy_binding: POLICY,
            generation: 1,
            minimum_activation_delay_slots: 1,
            registry_program: REGISTRY.to_bytes(),
            loader_program: loader.to_bytes(),
            programdata_address: reg_pd.to_bytes(),
            executable_hash: [0xa5; 32],
        })
        .unwrap();
        let ent_spl_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
            bump: ent_spl_bump,
            programdata_bump: ver_pd_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: spl_master.to_bytes(),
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
        .unwrap();

        let mut nf_seed = 950u32;
        let spl_nf = loop {
            let nk = digest(nf_seed);
            let sl = digest(nf_seed + 1);
            let nf = derive_nullifier_24(&nk, &sl);
            if pair_forest_output_lane_24(&nf).unwrap() == lane_spl_id {
                break nf;
            }
            nf_seed += 2;
        };
        let spl_nf_bytes = encode_digest24_canonical(&spl_nf);
        let (spl_marker, _) =
            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &spl_master, &spl_nf_bytes)
                .map_err(|e| anyhow!("{e:?}"))?;
        let (_, page0_spl_bump) = pool_v1_root_page_address(&POOL, &lane_spl_pk, 0);
        let (spl_auth, spl_auth_bump) = pool_v1_vault_authority_address(&POOL, &spl_master);
        let (_, spl_vault_bump) = pool_v1_vault_token_account_address(&POOL, &spl_master);
        let (spl_carrier_data, spl_delivery_digest) = make_carrier_payload(true);
        let spl_chg_cm = note_commitment_24(&derive_owner_key_24(&digest(62)), 10, M31(77), &digest(63));
        let spl_carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: spl_carrier_data,
        };
        let spl_prot = [spl_master, ckpt0_spl, lane_spl_pk, page0_spl, spl_marker, spl_vault, DEST, PAYOUT];

        let prep_spl_asq2 = |vcheck_mode: u8| -> Result<(LiteSVM, Instruction, [u8; 32])> {
            let mut s = prep_spl_pool(10_000_000)?;
            s.add_program(
                addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
                &noop_elf,
            )
            .map_err(|e| anyhow!("{e:?}"))?;
            s.add_program(addr(VERIFIER), &bad_ret_elf)
                .map_err(|e| anyhow!("{e:?}"))?;
            send_signed_multi(&mut s, &[&payer, &dep_auth], &[spl_dep_genesis_ix.clone()])
                .map_err(|e| anyhow!("{e}"))?;
            let mut ckpt_accs = vec![meta(spl_master, false, true)];
            for l in spl_lanes {
                ckpt_accs.push(meta(l, false, false));
            }
            ckpt_accs.extend([
                meta(ckpt0_spl, false, true),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ]);
            send_signed(
                &mut s,
                &payer,
                Instruction {
                    program_id: addr(POOL),
                    accounts: ckpt_accs,
                    data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
                },
            )
            .map_err(|e| anyhow!("{e}"))?;
            let ckpt =
                PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0_spl)).unwrap().data)
                    .unwrap();
            let lane_live =
                PairForestLaneState24::decode(&s.get_account(&addr(lane_spl_pk)).unwrap().data)
                    .unwrap();
            let req = PairForestTerminalRequest24 {
                verifier_profile: PROFILE,
                verifier_release: RELEASE,
                pool: POOL.to_bytes(),
                output_lane: lane_spl_id,
                checkpoint_sequence: 0,
                payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
                    pool: spl_master.to_bytes(),
                    deployment_domain: DOMAIN,
                    anchor_sequence: 0,
                    anchor_root: ckpt.global_root,
                    nullifier: spl_nf,
                    asset_id: M31(77),
                    amount: 10,
                    destination_token_account: DEST.to_bytes(),
                    change_commitment: spl_chg_cm,
                    fee_amount: 5,
                    fee_payout_token_account: PAYOUT.to_bytes(),
                    delivery_digest: spl_delivery_digest,
                }),
            };
            let expected_binding = compute_binding_24(&req, lane_live.tree.next_leaf_index);
            s.set_account(addr(reg_spl), Account { lamports: 10_000_000, data: reg_spl_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(ent_spl), Account { lamports: 10_000_000, data: ent_spl_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(VCHECK), Account { lamports: 50_000_000, data: make_vcheck_data(vcheck_mode, &expected_binding, 1768), owner: addr(VERIFIER), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(PROOF_KEY), Account { lamports: 50_000_000, data: vec![0u8; 66_220], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(DEST), Account { lamports: 10_000_000, data: token_acct_data(MINT, payer_pk, 0), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(PAYOUT), Account { lamports: 10_000_000, data: token_acct_data(MINT, payer_pk, 0), owner: addr(LEGACY_SPL_TOKEN_PROGRAM_ID), executable: false, rent_epoch: 0 }).unwrap();
            let mut ix_data = req.encode().unwrap().to_vec();
            ix_data.extend_from_slice(&[page0_spl_bump, 0, spl_auth_bump, spl_vault_bump]);
            let pool_ix = Instruction {
                program_id: addr(POOL),
                accounts: vec![
                    meta(spl_master, false, false),
                    meta(ckpt0_spl, false, false),
                    meta(lane_spl_pk, false, true),
                    meta(page0_spl, false, true),
                    meta(spl_marker, false, true),
                    meta(payer_pk, true, true),
                    meta(SYSTEM, false, false),
                    meta(reg_spl, false, false),
                    meta(ent_spl, false, false),
                    meta(VERIFIER, false, false),
                    meta(PROOF_KEY, false, false),
                    meta(MINT, false, false),
                    meta(spl_vault, false, true),
                    meta(DEST, false, true),
                    meta(spl_auth, false, false),
                    meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                    meta(PAYOUT, false, true),
                    meta(VCHECK, false, false),
                    meta(solana_program::sysvar::instructions::ID, false, false),
                ],
                data: ix_data,
            };
            Ok((s, pool_ix, expected_binding))
        };

        // Positive control: SPL mode-3 stub baseline succeeds cleanly and settles exact deltas
        {
            let (mut s, pool_ix, _) = prep_spl_asq2(3)?;
            let cu = send_signed_multi(&mut s, &[&payer], &[spl_carrier_ix.clone(), pool_ix])
                .map_err(|e| anyhow!("SPL mode-3 baseline failed: {e}"))?;
            let dest_amt = u64::from_le_bytes(s.get_account(&addr(DEST)).unwrap().data[64..72].try_into().unwrap());
            let payout_amt = u64::from_le_bytes(s.get_account(&addr(PAYOUT)).unwrap().data[64..72].try_into().unwrap());
            let lane_after = PairForestLaneState24::decode(&s.get_account(&addr(lane_spl_pk)).unwrap().data).unwrap();
            ensure!(dest_amt == 10_000 && payout_amt == 5_000 && lane_after.tree.next_leaf_index == 2);
            log.record_pos("asq2_g1_spl_mode3_baseline_ok", cu);
        }

        // R02: valid-magic ASR24V01 with valid afterstate but wrong binding_hash ([0x42; 32])
        {
            let (mut s, pool_ix, _) = prep_spl_asq2(1)?;
            let err = log.record_neg_multi(
                "asq2_r02_bad_binding_hash_rejected_before_custody",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x4153202d", 0x4153_202d),
                "R02 expected InvalidVerifierReturnData (0x4153202d), got: {err}"
            );
            ensure!(
                err.contains(&format!("{} invoke [2]", VERIFIER)),
                "R02 expected verifier stub CPI to run! logs: {err}"
            );
            ensure!(
                !err.contains("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA invoke"),
                "R02 FAILED: SPL Token custody CPI ran despite wrong binding_hash! logs: {err}"
            );
        }

        // R03: wrong return-data emitter (`ret_prog == PROOF_KEY != VERIFIER`) carrying valid ASR24V01 + exact binding_hash
        {
            let (mut s, pool_ix, _) = prep_spl_asq2(2)?;
            // Load child program at PROOF_KEY into programs_cache, then mark PROOF_KEY non-executable
            // so `validate_verifier_and_proof_accounts_w24` accepts PROOF_KEY while VERIFIER CPIs PROOF_KEY
            // (under SIMD-0162 `remove_accounts_executable_flag_checks`) to emit return data from PROOF_KEY.
            s.add_program(addr(PROOF_KEY), &bad_ret_elf)
                .map_err(|e| anyhow!("{e:?}"))?;
            let mut p_acct = s.get_account(&addr(PROOF_KEY)).unwrap();
            p_acct.executable = false;
            s.set_account(addr(PROOF_KEY), p_acct).unwrap();

            let err = log.record_neg_multi(
                "asq2_r03_wrong_return_data_program_rejected_before_custody",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x4153202d", 0x4153_202d),
                "R03 expected InvalidVerifierReturnData (0x4153202d), got: {err}"
            );
            ensure!(
                err.contains(&format!("{} invoke [2]", VERIFIER))
                    && err.contains(&format!("{} invoke [3]", PROOF_KEY)),
                "R03 expected VERIFIER [2] -> PROOF_KEY [3] CPI return-data proxy! logs: {err}"
            );
            ensure!(
                !err.contains("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA invoke"),
                "R03 FAILED: SPL Token custody CPI ran despite wrong ret_prog! logs: {err}"
            );
        }

        // R04a: ASQ2 delivery carrier digest mismatch -> DeliveryDigestMismatch (0x41532039) before verifier CPI
        {
            let (mut s, pool_ix, _) = prep_spl_asq2(3)?;
            let mut bad_carrier = spl_carrier_ix.clone();
            bad_carrier.data[POOL_V2_DELIVERY_RANGE_START] ^= 0xFF;
            let err = log.record_neg_multi(
                "asq2_r04_delivery_digest_mismatch",
                &mut s,
                &[&payer],
                &[bad_carrier, pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532039", 0x4153_2039),
                "R04a expected DeliveryDigestMismatch (0x41532039), got: {err}"
            );
            ensure!(
                !err.contains(&format!("{} invoke [2]", VERIFIER)),
                "R04a must reject before verifier CPI! logs: {err}"
            );
        }

        // R04b: ASQ2 missing delivery carrier instruction -> InvalidDeliveryCarrier (0x41532038) before verifier CPI
        {
            let (mut s, pool_ix, _) = prep_spl_asq2(3)?;
            let err = log.record_neg_multi(
                "asq2_r04_missing_delivery_carrier",
                &mut s,
                &[&payer],
                &[pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532038", 0x4153_2038),
                "R04b expected InvalidDeliveryCarrier (0x41532038), got: {err}"
            );
            ensure!(
                !err.contains(&format!("{} invoke [2]", VERIFIER)),
                "R04b must reject before verifier CPI! logs: {err}"
            );
        }

        // R04c: ASQ2 wrong instructions sysvar account -> InvalidInstructionsSysvar (0x41532037) before verifier CPI
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            pool_ix.accounts[18] = meta(EXTRA_KEY, false, false);
            let err = log.record_neg_multi(
                "asq2_r04_wrong_instructions_sysvar",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532037", 0x4153_2037),
                "R04c expected InvalidInstructionsSysvar (0x41532037), got: {err}"
            );
            ensure!(
                !err.contains(&format!("{} invoke [2]", VERIFIER)),
                "R04c must reject before verifier CPI! logs: {err}"
            );
        }

        // R05: non-zero unused next_page_bump on SamePage (cursor == 4) ASQ2 -> InvalidInstructionData
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            let hint_start = pool_ix.data.len() - 4;
            pool_ix.data[hint_start + 1] = 1; // unused next_page_bump != 0
            let err = log.record_neg_multi(
                "asq2_r05_nonzero_unused_next_page_bump",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err.contains("InvalidInstructionData"),
                "R05 expected InvalidInstructionData, got: {err}"
            );
            ensure!(
                !err.contains(&format!("{} invoke [2]", VERIFIER)),
                "R05 must reject before verifier CPI! logs: {err}"
            );
        }

        // R06: ASQ2 SPL post-CPI exact withdrawal delta validation -> TokenBalanceDeltaMismatch (0x4153201c)
        {
            let (mut s, pool_ix, _) = prep_spl_asq2(3)?;
            s.add_program(addr(LEGACY_SPL_TOKEN_PROGRAM_ID), &noop_elf)
                .map_err(|e| anyhow!("{e:?}"))?;
            let err = log.record_neg_multi(
                "asq2_r06_spl_post_cpi_delta_mismatch",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x4153201c", 0x4153_201c),
                "R06 expected TokenBalanceDeltaMismatch (0x4153201c), got: {err}"
            );
        }

        // R08a..e: vcheck account owner, exact 1,768-byte length, read-only, and non-signer checks -> 0x41532028
        {
            let (mut s, pool_ix, expected_binding) = prep_spl_asq2(3)?;
            s.set_account(
                addr(VCHECK),
                Account {
                    lamports: 50_000_000,
                    data: make_vcheck_data(3, &expected_binding, 1768),
                    owner: addr(SYSTEM),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
            let err = log.record_neg_multi(
                "asq2_r08_vcheck_wrong_owner",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532028", 0x4153_2028),
                "R08a expected InvalidVerifierProofAccount (0x41532028), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R08a ran verifier CPI!");
        }
        for (name, bad_len) in [
            ("asq2_r08_vcheck_wrong_len_short", 1767usize),
            ("asq2_r08_vcheck_wrong_len_long", 1769usize),
        ] {
            let (mut s, pool_ix, expected_binding) = prep_spl_asq2(3)?;
            s.set_account(
                addr(VCHECK),
                Account {
                    lamports: 50_000_000,
                    data: make_vcheck_data(3, &expected_binding, bad_len),
                    owner: addr(VERIFIER),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
            let err = log.record_neg_multi(
                name,
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532028", 0x4153_2028),
                "{name} expected InvalidVerifierProofAccount (0x41532028), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "{name} ran verifier CPI!");
        }
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            pool_ix.accounts[17].is_writable = true;
            let err = log.record_neg_multi(
                "asq2_r08_vcheck_writable",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532028", 0x4153_2028),
                "R08d expected InvalidVerifierProofAccount (0x41532028), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R08d ran verifier CPI!");
        }
        {
            let (mut s, mut pool_ix, expected_binding) = prep_spl_asq2(3)?;
            let vc_kp = Keypair::new();
            let vc_pk = Pubkey::new_from_array(vc_kp.pubkey().to_bytes());
            s.set_account(
                vc_kp.pubkey(),
                Account {
                    lamports: 50_000_000,
                    data: make_vcheck_data(3, &expected_binding, 1768),
                    owner: addr(VERIFIER),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
            pool_ix.accounts[17] = meta(vc_pk, true, false);
            let err = log.record_neg_multi(
                "asq2_r08_vcheck_signer",
                &mut s,
                &[&payer, &vc_kp],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532028", 0x4153_2028),
                "R08e expected InvalidVerifierProofAccount (0x41532028), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R08e ran verifier CPI!");
        }

        // R09: pre-existing Pool-owned zeroed marker below rent floor (1 lamport) -> InvalidNullifierMarkerAccount (0x41532025)
        {
            let (mut s, pool_ix, _) = prep_spl_asq2(3)?;
            s.set_account(
                addr(spl_marker),
                Account {
                    lamports: 1,
                    data: vec![0u8; 48],
                    owner: addr(POOL),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
            let err = log.record_neg_multi(
                "asq2_r09_preexisting_pool_owned_marker_underrent",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532025", 0x4153_2025),
                "R09 expected InvalidNullifierMarkerAccount (0x41532025), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R09 ran verifier CPI!");
        }

        // R10: forged Pool-owned CP24 checkpoint copied to non-PDA address EXTRA_KEY -> InvalidPoolStateAddress (0x41532009)
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            let ckpt_acct = s.get_account(&addr(ckpt0_spl)).unwrap();
            s.set_account(addr(EXTRA_KEY), ckpt_acct).unwrap();
            pool_ix.accounts[1] = meta(EXTRA_KEY, false, false);
            let prot_r10 = [spl_master, ckpt0_spl, EXTRA_KEY, lane_spl_pk, page0_spl, spl_marker, spl_vault, DEST, PAYOUT];
            let err = log.record_neg_multi(
                "asq2_r10_forged_ckpt_non_pda",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &prot_r10,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532009", 0x4153_2009),
                "R10 expected InvalidPoolStateAddress (0x41532009), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R10 ran verifier CPI!");
        }

        // L01: ASQ2 wrong req.output_lane (with matching mode-3 stub binding so removing
        // `req.output_lane != expected_lane_id` in decode_and_validate_inputs_w24 accepts & settles!)
        // -> VerifierDispatchIdentityMismatch (0x4153202b) before verifier CPI
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            let hint_split = pool_ix.data.len() - 4;
            let hints = pool_ix.data[hint_split..].to_vec();
            let mut req_m = PairForestTerminalRequest24::decode(&pool_ix.data[..hint_split]).unwrap();
            req_m.output_lane = (lane_spl_id + 1) & 7;
            let lane_live =
                PairForestLaneState24::decode(&s.get_account(&addr(lane_spl_pk)).unwrap().data).unwrap();
            let mut_binding = compute_binding_24(&req_m, lane_live.tree.next_leaf_index);
            s.set_account(
                addr(VCHECK),
                Account {
                    lamports: 50_000_000,
                    data: make_vcheck_data(3, &mut_binding, 1768),
                    owner: addr(VERIFIER),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
            let mut d = req_m.encode().unwrap().to_vec();
            d.extend_from_slice(&hints);
            pool_ix.data = d;
            let err = log.record_neg_multi(
                "asq2_l01_wrong_output_lane",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x4153202b", 0x4153_202b),
                "L01 expected VerifierDispatchIdentityMismatch (0x4153202b), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "L01 ran verifier CPI!");
        }

        // L02: ASQ2 wrong req.checkpoint_sequence (1 vs ckpt.sequence 0, with matching mode-3 stub
        // binding so removing `ckpt.sequence != req.checkpoint_sequence` in check_inputs_identity_w24
        // accepts & settles!) -> VerifierDispatchIdentityMismatch (0x4153202b) before verifier CPI
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            let hint_split = pool_ix.data.len() - 4;
            let hints = pool_ix.data[hint_split..].to_vec();
            let mut req_m = PairForestTerminalRequest24::decode(&pool_ix.data[..hint_split]).unwrap();
            req_m.checkpoint_sequence = 1;
            let lane_live =
                PairForestLaneState24::decode(&s.get_account(&addr(lane_spl_pk)).unwrap().data).unwrap();
            let mut_binding = compute_binding_24(&req_m, lane_live.tree.next_leaf_index);
            s.set_account(
                addr(VCHECK),
                Account {
                    lamports: 50_000_000,
                    data: make_vcheck_data(3, &mut_binding, 1768),
                    owner: addr(VERIFIER),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
            let mut d = req_m.encode().unwrap().to_vec();
            d.extend_from_slice(&hints);
            pool_ix.data = d;
            let err = log.record_neg_multi(
                "asq2_l02_wrong_checkpoint_sequence",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x4153202b", 0x4153_202b),
                "L02 expected VerifierDispatchIdentityMismatch (0x4153202b), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "L02 ran verifier CPI!");
        }

        // L03: ASQ2 wrong payment.anchor_sequence (1 vs ckpt.sequence 0, with matching mode-3 stub
        // binding so removing `ckpt.sequence != anchor_sequence` in check_inputs_identity_w24
        // accepts & settles!) -> VerifierDispatchIdentityMismatch (0x4153202b) before verifier CPI
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            let hint_split = pool_ix.data.len() - 4;
            let hints = pool_ix.data[hint_split..].to_vec();
            let mut req_m = PairForestTerminalRequest24::decode(&pool_ix.data[..hint_split]).unwrap();
            if let PaymentPublic24::Withdrawal(ref mut w) = req_m.payment {
                w.anchor_sequence = 1;
            }
            let lane_live =
                PairForestLaneState24::decode(&s.get_account(&addr(lane_spl_pk)).unwrap().data).unwrap();
            let mut_binding = compute_binding_24(&req_m, lane_live.tree.next_leaf_index);
            s.set_account(
                addr(VCHECK),
                Account {
                    lamports: 50_000_000,
                    data: make_vcheck_data(3, &mut_binding, 1768),
                    owner: addr(VERIFIER),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
            let mut d = req_m.encode().unwrap().to_vec();
            d.extend_from_slice(&hints);
            pool_ix.data = d;
            let err = log.record_neg_multi(
                "asq2_l03_wrong_anchor_sequence",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x4153202b", 0x4153_202b),
                "L03 expected VerifierDispatchIdentityMismatch (0x4153202b), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "L03 ran verifier CPI!");
        }

        // Native SOL ASQ2 baseline for R07 (native vault rent floor) and R15 (ASQ2 require_unique_accounts)
        let (reg_sol, reg_sol_bump) =
            aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &sol_master);
        let (ent_sol, ent_sol_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
            &REGISTRY,
            &sol_master,
            &PROFILE,
            &RELEASE,
        );
        let reg_sol_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
            bump: reg_sol_bump,
            programdata_bump: reg_pd_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: sol_master.to_bytes(),
            authority: [0; 32],
            policy_binding: POLICY,
            generation: 1,
            minimum_activation_delay_slots: 1,
            registry_program: REGISTRY.to_bytes(),
            loader_program: loader.to_bytes(),
            programdata_address: reg_pd.to_bytes(),
            executable_hash: [0xa5; 32],
        })
        .unwrap();
        let ent_sol_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
            bump: ent_sol_bump,
            programdata_bump: ver_pd_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: sol_master.to_bytes(),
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
        .unwrap();
        let mut sol_nf_seed = 1100u32;
        let sol_nf = loop {
            let nk = digest(sol_nf_seed);
            let sl = digest(sol_nf_seed + 1);
            let nf = derive_nullifier_24(&nk, &sl);
            if pair_forest_output_lane_24(&nf).unwrap() == lane_sol_id {
                break nf;
            }
            sol_nf_seed += 2;
        };
        let sol_nf_bytes = encode_digest24_canonical(&sol_nf);
        let (sol_marker, _) =
            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &sol_master, &sol_nf_bytes)
                .map_err(|e| anyhow!("{e:?}"))?;
        let (_, page0_sol_bump) = pool_v1_root_page_address(&POOL, &lane_sol_pk, 0);
        let (_, sol_vault_bump) = pool_v1_native_vault_address(&POOL, &sol_master);
        let (sol_carrier_data, sol_delivery_digest) = make_carrier_payload(true);
        let sol_chg_cm = note_commitment_24(&derive_owner_key_24(&digest(72)), 5, M31(1), &digest(73));
        let sol_carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: sol_carrier_data,
        };
        let sol_asq2_prot = [sol_master, ckpt0, lane_sol_pk, page0_sol, sol_marker, sol_vault, DEST, PAYOUT];

        let prep_sol_asq2 = |vault_lamports: u64, dest_pk: Pubkey, payout_pk: Pubkey| -> Result<(LiteSVM, Instruction)> {
            let mut s = prep_sol_pool()?;
            s.add_program(
                addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
                &noop_elf,
            )
            .map_err(|e| anyhow!("{e:?}"))?;
            s.add_program(addr(VERIFIER), &bad_ret_elf)
                .map_err(|e| anyhow!("{e:?}"))?;
            send_signed(&mut s, &payer, base_sol_dep.clone()).map_err(|e| anyhow!("{e}"))?;
            send_signed(&mut s, &payer, make_ckpt_ix(ckpt0)).map_err(|e| anyhow!("{e}"))?;
            let ckpt =
                PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0)).unwrap().data).unwrap();
            let lane_live =
                PairForestLaneState24::decode(&s.get_account(&addr(lane_sol_pk)).unwrap().data)
                    .unwrap();
            let req = PairForestTerminalRequest24 {
                verifier_profile: PROFILE,
                verifier_release: RELEASE,
                pool: POOL.to_bytes(),
                output_lane: lane_sol_id,
                checkpoint_sequence: 0,
                payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
                    pool: sol_master.to_bytes(),
                    deployment_domain: DOMAIN,
                    anchor_sequence: 0,
                    anchor_root: ckpt.global_root,
                    nullifier: sol_nf,
                    asset_id: M31(1),
                    amount: 40,
                    destination_token_account: dest_pk.to_bytes(),
                    change_commitment: sol_chg_cm,
                    fee_amount: 5,
                    fee_payout_token_account: payout_pk.to_bytes(),
                    delivery_digest: sol_delivery_digest,
                }),
            };
            let expected_binding = compute_binding_24(&req, lane_live.tree.next_leaf_index);
            let mut v_acct = s.get_account(&addr(sol_vault)).unwrap();
            v_acct.lamports = vault_lamports;
            s.set_account(addr(sol_vault), v_acct).unwrap();
            s.set_account(addr(reg_sol), Account { lamports: 10_000_000, data: reg_sol_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(ent_sol), Account { lamports: 10_000_000, data: ent_sol_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(VCHECK), Account { lamports: 50_000_000, data: make_vcheck_data(3, &expected_binding, 1768), owner: addr(VERIFIER), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(PROOF_KEY), Account { lamports: 50_000_000, data: vec![0u8; 66_220], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(DEST), Account { lamports: 10_000_000, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
            s.set_account(addr(PAYOUT), Account { lamports: 10_000_000, data: vec![], owner: addr(SYSTEM), executable: false, rent_epoch: 0 }).unwrap();
            let mut ix_data = req.encode().unwrap().to_vec();
            ix_data.extend_from_slice(&[page0_sol_bump, 0, 0, sol_vault_bump]);
            let pool_ix = Instruction {
                program_id: addr(POOL),
                accounts: vec![
                    meta(sol_master, false, false),
                    meta(ckpt0, false, false),
                    meta(lane_sol_pk, false, true),
                    meta(page0_sol, false, true),
                    meta(sol_marker, false, true),
                    meta(payer_pk, true, true),
                    meta(SYSTEM, false, false),
                    meta(reg_sol, false, false),
                    meta(ent_sol, false, false),
                    meta(VERIFIER, false, false),
                    meta(PROOF_KEY, false, false),
                    meta(sol_vault, false, true),
                    meta(dest_pk, false, true),
                    meta(payout_pk, false, true),
                    meta(VCHECK, false, false),
                    meta(solana_program::sysvar::instructions::ID, false, false),
                ],
                data: ix_data,
            };
            Ok((s, pool_ix))
        };

        // Positive control: Native SOL mode-3 stub baseline succeeds cleanly
        {
            let (mut s, pool_ix) = prep_sol_asq2(100_000_000, DEST, PAYOUT)?;
            let cu = send_signed_multi(&mut s, &[&payer], &[sol_carrier_ix.clone(), pool_ix])
                .map_err(|e| anyhow!("SOL mode-3 baseline failed: {e}"))?;
            ensure!(s.get_account(&addr(sol_vault)).unwrap().lamports == 55_000_000);
            ensure!(s.get_account(&addr(DEST)).unwrap().lamports == 50_000_000);
            ensure!(s.get_account(&addr(PAYOUT)).unwrap().lamports == 15_000_000);
            log.record_pos("asq2_g1_sol_mode3_baseline_ok", cu);
        }

        // R07a: native vault balance == (wd + fee) == 45,000,000 lamports (exact 0-lamport closure drain!)
        // Individual withdrawal (45M - 40M = 5M >= rent_min) and individual fee (45M - 5M = 40M >= rent_min)
        // both pass; ONLY combined `after < rent_min` rejects with InsufficientVaultFunds (0x41532031) before CPI.
        // Removing `after < rent_min` drains the vault to 0 lamports, bypassing Solana's InsufficientFundsForRent!
        {
            let (mut s, pool_ix) = prep_sol_asq2(45_000_000, DEST, PAYOUT)?;
            let err = log.record_neg_multi(
                "asq2_r07_native_vault_zero_drain_below_rent_floor",
                &mut s,
                &[&payer],
                &[sol_carrier_ix.clone(), pool_ix],
                &sol_asq2_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532031", 0x4153_2031),
                "R07a expected InsufficientVaultFunds (0x41532031), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R07a ran verifier CPI!");
        }

        // R07b: native vault balance == (wd + fee + 1) == 45,000,001 lamports (after = 1 < rent_min)
        // Must reject BEFORE verifier CPI with InsufficientVaultFunds (0x41532031), not SVM InsufficientFundsForRent.
        {
            let (mut s, pool_ix) = prep_sol_asq2(45_000_001, DEST, PAYOUT)?;
            let err = log.record_neg_multi(
                "asq2_r07_native_vault_1_lamport_below_rent_floor",
                &mut s,
                &[&payer],
                &[sol_carrier_ix.clone(), pool_ix],
                &sol_asq2_prot,
            )?;
            ensure!(
                err_matches_code(&err, "0x41532031", 0x4153_2031),
                "R07b expected InsufficientVaultFunds (0x41532031), got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R07b ran verifier CPI!");
        }

        // R15: ASQ2 global require_unique_accounts — alias DEST into PAYOUT with matching payment fields
        // so every downstream check would pass if require_unique_accounts(accounts) were removed!
        {
            let (mut s, pool_ix) = prep_sol_asq2(100_000_000, DEST, DEST)?;
            let err = log.record_neg_multi(
                "asq2_r15_duplicate_dest_and_payout_accounts",
                &mut s,
                &[&payer],
                &[sol_carrier_ix, pool_ix],
                &sol_asq2_prot,
            )?;
            ensure!(
                err.contains("InvalidArgument"),
                "R15 expected InvalidArgument from require_unique_accounts, got: {err}"
            );
            ensure!(!err.contains(&format!("{} invoke [2]", VERIFIER)), "R15 ran verifier CPI!");
        }

        // Pool + real pinned verifier (86bd5702...): wrong output_lane and wrong checkpoint_sequence
        // (placed after Section 6 mode-3 stub killers so L01..L03 are killed by full acceptance first).
        {
            let (mut s, mut pool_ix, _) = prep_spl_asq2(3)?;
            s.add_program(addr(VERIFIER), &real_verifier_elf)
                .map_err(|e| anyhow!("{e:?}"))?;
            let hint_split = pool_ix.data.len() - 4;
            let hints = pool_ix.data[hint_split..].to_vec();
            let base_req = PairForestTerminalRequest24::decode(&pool_ix.data[..hint_split]).unwrap();

            let mut req_bad_lane = base_req;
            req_bad_lane.output_lane = (lane_spl_id + 1) & 7;
            let mut d1 = req_bad_lane.encode().unwrap().to_vec();
            d1.extend_from_slice(&hints);
            pool_ix.data = d1;
            let err_pl1 = log.record_neg_multi(
                "asq2_real_verifier_wrong_output_lane",
                &mut s,
                &[&payer],
                &[spl_carrier_ix.clone(), pool_ix.clone()],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err_pl1, "0x4153202b", 0x4153_202b),
                "asq2_real_verifier_wrong_output_lane expected VerifierDispatchIdentityMismatch (0x4153202b), got: {err_pl1}"
            );
            ensure!(
                !err_pl1.contains(&format!("{} invoke [2]", VERIFIER)),
                "asq2_real_verifier_wrong_output_lane ran verifier CPI!"
            );

            let mut req_bad_ckpt = base_req;
            req_bad_ckpt.checkpoint_sequence = 1;
            let mut d2 = req_bad_ckpt.encode().unwrap().to_vec();
            d2.extend_from_slice(&hints);
            pool_ix.data = d2;
            let err_pl2 = log.record_neg_multi(
                "asq2_real_verifier_wrong_checkpoint_sequence",
                &mut s,
                &[&payer],
                &[spl_carrier_ix, pool_ix],
                &spl_prot,
            )?;
            ensure!(
                err_matches_code(&err_pl2, "0x4153202b", 0x4153_202b),
                "asq2_real_verifier_wrong_checkpoint_sequence expected VerifierDispatchIdentityMismatch (0x4153202b), got: {err_pl2}"
            );
            ensure!(
                !err_pl2.contains(&format!("{} invoke [2]", VERIFIER)),
                "asq2_real_verifier_wrong_checkpoint_sequence ran verifier CPI!"
            );
        }
    }

    let neg_count = log.rows.iter().filter(|r| r["kind"] == "negative").count();
    let pos_count = log.rows.iter().filter(|r| r["kind"] == "positive").count();
    println!(
        "ALL {}/{} V2-PIN-2 negative & lifecycle tests passed ({neg_count} negative, {pos_count} positive).",
        log.rows.len(),
        log.rows.len()
    );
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
