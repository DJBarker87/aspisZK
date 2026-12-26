//! Conformance and robustness test suite for the pinned V2-PIN-6 programs running in LiteSVM.
//!
//! Exercises all four pinned V2-PIN-6 SBF v3 ELFs (`aspis_pool.so`,
//! `aspis_r1_cost_probe_program.so`, `aspis_registry.so`, `aspis_upload.so`) under signed
//! `VersionedTransaction::V1` execution with signature verification enabled.
//!
//! Systematic input families:
//! 1. `valid_lifecycle_and_payments` — genesis SOL/SPL lifecycles staged via `aspis_upload`,
//!    8-payment matrix, expiry boundaries, multi-decimal SPL pools, direct verifier & close,
//!    and registry lifecycle.
//! 2. `truncated_and_malformed_proof` — truncated/oversized staged proof buffers, bad headers,
//!    corrupt semantic row headers, retired width-8 opcodes, malformed instruction payloads.
//! 3. `section_boundary_bitflips` — single-bit flips (LSB and MSB) at every section and
//!    sub-section boundary of the 66,220-byte staged account (848 B afterstate + 65,372 B proof).
//! 4. `non_canonical_field_elements` — `P`, `P+1`, `u32::MAX-1`, `u32::MAX` injected across
//!    every field-element region in proof, afterstate, payment statement, deposit, and init.
//! 5. `account_order_owner_signer_writable` — adjacent and cross-role account swaps, wrong
//!    account owners, missing required signers, unexpected extra signers, flipped writables.
//! 6. `duplicated_accounts` — every pairwise account alias `(i, j)` across `ASQ2` (SPL & SOL),
//!    direct verifier `ASQ2`, `AS2I`, `AS2D`, `AS2C`, `aspis_upload`, `close_checkpoint`, and
//!    `aspis_registry`, plus wrong account counts.
//! 7. `nullifier_reuse` — replay of every settled payment, distinct second spend with same
//!    nullifier, and pre-occupied/corrupted nullifier marker accounts.
//! 8. `expired_payments` — clock past expiry (`expiry+1`, `expiry+100`, `u32::MAX`, `u32::MAX+1`,
//!    `u64::MAX`), proof generated in the past, post-proving expiry edits and byte flips.
//! 9. `spl_mint_and_decimals` — wrong mint account, mismatched token-account mints, wrong token
//!    program (incl. Token-2022), malformed/uninitialized/extended mints & token accounts,
//!    out-of-range and overflowing decimals (`14..=18`, `19..=255`), and SOL/SPL cross-confusion.
//! 10. `randomized_fuzz_wave` — seeded deterministic `xoshiro256**` fuzz wave across all four
//!     pinned programs in LiteSVM.
//!
//! Usage:
//!   v2_pin6_fuzz6 <pool.so> <verifier.so> <registry.so> <upload.so> <spl_noop.so> <out.json> <cache_dir>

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
use aspis_r1_cost_probe::f5w24_format::{
    C1_LEAF_BYTES, C2_LEAF_BYTES, FINAL_BYTES, FOLDED_LEAF_BYTES,
    FOLDED_ROOT_BYTES, F_BYTES, G_BYTES, HEADER_BYTES, INACTIVE_BYTES,
    OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_HEADER,
    OFF_INACTIVE, OFF_NODES, OFF_OOD, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1, OFF_SEMANTIC,
    OOD_ENDPOINTS_BYTES, OPENING_BYTES, PROOF_BYTES, QUERIES, ROUND_BYTES,
    SLOT_NODES, slot_offset,
};
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_registry::{
    encode_initialize_registry_v1, encode_schedule_profile_v1, encode_simple_mutation_v1,
    pool_v1_verifier_entry_address, pool_v1_verifier_registry_address, RegistryMutationOpcodeV1,
};
use aspis_statement::pool_v1::f5w24_types::{
    expiry_slot_after_24, pair_forest_output_lane_24, terminal_result_binding_hash_24,
    OutputNoteWitness24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PairInputNoteWitness24,
    PairLeafWitness24, PairLiveSnapshot24, PrivateTransferPublic24,
    WithdrawalPublic24, DEFAULT_EXPIRY_WINDOW_SLOTS_24, PAIR_CAPACITY_24,
    ROOT_PAGE_24_HEADER_BYTES, TREE_STATE_24_BYTES,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24, derive_owner_key_24,
    encode_digest24_canonical, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::VALUE_LIMIT;
use aspis_upload::{CLOSE_TAG as UPLOAD_CLOSE_TAG, WRITE_TAG as UPLOAD_WRITE_TAG};
use litesvm::LiteSVM;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

// Expected pinned V2-PIN-6 ELF SHA-256 hashes (docs/v2-128/pin18/pin18-elf.tsv).
const PIN6_POOL_SHA: &str = "74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486";
const PIN6_VERIFIER_SHA: &str = "e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed";
const PIN6_REGISTRY_SHA: &str = "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328";
const PIN6_UPLOAD_SHA: &str = "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f";

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);
const MINT_B: Pubkey = Pubkey::new_from_array([0x43; 32]);
const MINT_C: Pubkey = Pubkey::new_from_array([0x45; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const UPLOAD_PROG: Pubkey = Pubkey::new_from_array([0x49; 32]);
const FOREIGN_PROG: Pubkey = Pubkey::new_from_array([0x99; 32]);
const TOKEN_2022_PROG: Pubkey =
    Pubkey::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const STRICT_LIMIT: u32 = 1_299_999;
const NEG_LIMIT: u32 = 1_400_000;
const STAGED_BYTES: usize = TREE_STATE_24_BYTES + PROOF_BYTES; // 848 + 65372 = 66220
const EXPIRED_CODE_STR: &str = "Custom(1095966779)"; // 0x4153_203B PaymentExpired
const FUZZ_SEED: u64 = 0x5632_5049_4E36_465Au64; // "V2PIN6FZ"

const PROFILE: [u8; 32] = [
    0xdb, 0x47, 0xc8, 0xa2, 0x3d, 0x29, 0x1b, 0x4f, 0x0e, 0x32, 0x1a, 0xf8, 0x2f, 0xe5, 0x66, 0xee,
    0xe7, 0x98, 0x68, 0xe5, 0x79, 0x13, 0x55, 0xe6, 0x53, 0x78, 0x79, 0x52, 0x97, 0x05, 0x19, 0xef,
];
const RELEASE: [u8; 32] = [
    0x84, 0x7c, 0x81, 0xe2, 0xb6, 0xaa, 0xc3, 0xb1, 0x4f, 0x50, 0x58, 0xb7, 0xb9, 0x77, 0xf4, 0x44,
    0x43, 0x14, 0x62, 0xa4, 0xc2, 0xae, 0x07, 0xc5, 0x87, 0x62, 0xe8, 0x53, 0x76, 0xf1, 0x3b, 0x14,
];

fn addr(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn kp_pk(k: &Keypair) -> Pubkey {
    Pubkey::new_from_array(k.pubkey().to_bytes())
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
    .map_err(|e| anyhow!("set_account {k}: {e:?}"))
}

// Deterministic xoshiro256** PRNG for reproducible fuzzing.
struct Xoshiro256([u64; 4]);
impl Xoshiro256 {
    fn from_seed(mut seed: u64) -> Self {
        let mut s = [0u64; 4];
        for slot in &mut s {
            seed = seed.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            *slot = z ^ (z >> 31);
        }
        Self(s)
    }
    fn next_u64(&mut self) -> u64 {
        let res = self.0[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.0[1] << 17;
        self.0[2] ^= self.0[0];
        self.0[3] ^= self.0[1];
        self.0[1] ^= self.0[2];
        self.0[0] ^= self.0[3];
        self.0[2] ^= t;
        self.0[3] = self.0[3].rotate_left(45);
        res
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for chunk in buf.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
    }
}

struct LcgRng(u64);
impl LcgRng {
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
    d[36..44].copy_from_slice(&100_000_000_000_000_000u64.to_le_bytes());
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

fn send_signed_tx(
    s: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair],
    cu_limit: u32,
) -> std::result::Result<(u64, usize, Vec<u8>), String> {
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(cu_limit)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = match v1::Message::try_compile_with_config(
        &signers[0].pubkey(),
        ixs,
        s.latest_blockhash(),
        config,
    ) {
        Ok(m) => VersionedMessage::V1(m),
        Err(e) => return Err(format!("compile_error: {e:?}")),
    };
    let tx = match VersionedTransaction::try_new(msg, signers) {
        Ok(t) => t,
        Err(e) => return Err(format!("sign_error: {e:?}")),
    };
    let tx_bytes = wincode::serialize(&tx).map(|b| b.len()).unwrap_or(0);
    match s.send_transaction(tx) {
        Ok(res) => Ok((res.compute_units_consumed, tx_bytes, res.return_data.data)),
        Err(e) => Err(format!("{e:?}")),
    }
}

fn make_upload_write_ix(target: Pubkey, base: Pubkey, seed: &str, offset: u32, bytes: &[u8]) -> Instruction {
    let mut data = Vec::with_capacity(1 + 1 + seed.len() + 4 + bytes.len());
    data.push(UPLOAD_WRITE_TAG);
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(bytes);
    Instruction {
        program_id: addr(UPLOAD_PROG),
        accounts: vec![meta(target, false, true), meta(base, true, false)],
        data,
    }
}

fn make_upload_close_ix(target: Pubkey, base: Pubkey, seed: &str) -> Instruction {
    let mut data = Vec::with_capacity(2 + seed.len());
    data.push(UPLOAD_CLOSE_TAG);
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    Instruction {
        program_id: addr(UPLOAD_PROG),
        accounts: vec![meta(target, false, true), meta(base, true, true)],
        data,
    }
}

fn snap_accounts(s: &LiteSVM, keys: &[Pubkey]) -> Vec<Option<Account>> {
    keys.iter().map(|k| s.get_account(&addr(*k))).collect()
}

fn first_diff_account(keys: &[Pubkey], before: &[Option<Account>], after: &[Option<Account>]) -> Option<String> {
    for ((k, b), a) in keys.iter().zip(before.iter()).zip(after.iter()) {
        if b != a {
            return Some(format!(
                "account {k} mutated: before_exists={} lamports={:?} len={:?} owner={:?}, after_exists={} lamports={:?} len={:?} owner={:?}",
                b.is_some(),
                b.as_ref().map(|x| x.lamports),
                b.as_ref().map(|x| x.data.len()),
                b.as_ref().map(|x| x.owner),
                a.is_some(),
                a.as_ref().map(|x| x.lamports),
                a.as_ref().map(|x| x.data.len()),
                a.as_ref().map(|x| x.owner),
            ));
        }
    }
    None
}

#[derive(Default)]
struct CategoryStats {
    total: usize,
    accepted: usize,
    rejected: usize,
    anomalies: usize,
    cu_budget_hits_on_neg: usize,
    max_cu: u64,
    max_cu_case: String,
}

struct Recorder {
    categories: BTreeMap<String, CategoryStats>,
    accepted_records: Vec<Value>,
    anomalies: Vec<Value>,
    max_cu_overall: u64,
    max_cu_case_overall: String,
    max_cu_asq2: u64,
    max_cu_asq2_case: String,
}

impl Recorder {
    fn new() -> Self {
        Self {
            categories: BTreeMap::new(),
            accepted_records: Vec::new(),
            anomalies: Vec::new(),
            max_cu_overall: 0,
            max_cu_case_overall: String::new(),
            max_cu_asq2: 0,
            max_cu_asq2_case: String::new(),
        }
    }

    fn record_pos(
        &mut self,
        category: &str,
        name: &str,
        program: &str,
        instruction: &str,
        cu: u64,
        extra: Value,
    ) {
        let st = self.categories.entry(category.to_string()).or_default();
        st.total += 1;
        st.accepted += 1;
        if cu > st.max_cu {
            st.max_cu = cu;
            st.max_cu_case = name.to_string();
        }
        if cu > self.max_cu_overall {
            self.max_cu_overall = cu;
            self.max_cu_case_overall = name.to_string();
        }
        if instruction == "ASQ2" && cu > self.max_cu_asq2 {
            self.max_cu_asq2 = cu;
            self.max_cu_asq2_case = name.to_string();
        }
        self.accepted_records.push(json!({
            "category": category,
            "case": name,
            "program": program,
            "instruction": instruction,
            "cu": cu,
            "detail": extra
        }));
    }

    fn record_neg(
        &mut self,
        category: &str,
        name: &str,
        s: &mut LiteSVM,
        ixs: &[Instruction],
        signers: &[&Keypair],
        protected: &[Pubkey],
        reproducer_desc: &str,
    ) -> Result<String> {
        let fee_payer_pk = kp_pk(signers[0]);
        let fee_before = s.get_account(&addr(fee_payer_pk));
        let before = snap_accounts(s, protected);
        s.expire_blockhash();
        let res = send_signed_tx(s, ixs, signers, NEG_LIMIT);
        let after = snap_accounts(s, protected);
        let fee_after = s.get_account(&addr(fee_payer_pk));
        let st = self.categories.entry(category.to_string()).or_default();
        st.total += 1;

        match res {
            Ok((cu, tx_bytes, _)) => {
                st.accepted += 1;
                st.anomalies += 1;
                if cu > st.max_cu {
                    st.max_cu = cu;
                    st.max_cu_case = name.to_string();
                }
                if cu > self.max_cu_overall {
                    self.max_cu_overall = cu;
                    self.max_cu_case_overall = name.to_string();
                }
                let diff = first_diff_account(protected, &before, &after);
                self.anomalies.push(json!({
                    "kind": "unexpected_acceptance",
                    "category": category,
                    "case": name,
                    "cu": cu,
                    "tx_bytes": tx_bytes,
                    "state_diff": diff,
                    "reproducer": reproducer_desc
                }));
                Ok(format!("UNEXPECTED_OK(cu={cu})"))
            }
            Err(err) => {
                st.rejected += 1;
                if err.contains("ComputationalBudgetExceeded") || err.contains("exceeded CUs") {
                    st.cu_budget_hits_on_neg += 1;
                }
                if err.contains("AlreadyProcessed") {
                    st.anomalies += 1;
                    self.anomalies.push(json!({
                        "kind": "already_processed_not_program_rejection",
                        "category": category,
                        "case": name,
                        "error": err,
                        "reproducer": reproducer_desc
                    }));
                }
                if let Some(diff) = first_diff_account(protected, &before, &after) {
                    st.anomalies += 1;
                    self.anomalies.push(json!({
                        "kind": "state_mutated_on_error",
                        "category": category,
                        "case": name,
                        "error": err,
                        "state_diff": diff,
                        "reproducer": reproducer_desc
                    }));
                }
                // Also verify fee_payer data/owner/executable did not change.
                if let (Some(fb), Some(fa)) = (&fee_before, &fee_after) {
                    if fb.data != fa.data || fb.owner != fa.owner || fb.executable != fa.executable {
                        st.anomalies += 1;
                        self.anomalies.push(json!({
                            "kind": "fee_payer_metadata_mutated_on_error",
                            "category": category,
                            "case": name,
                            "error": err,
                            "reproducer": reproducer_desc
                        }));
                    }
                }
                Ok(err)
            }
        }
    }

    fn record_anomaly(&mut self, category: &str, name: &str, kind: &str, detail: &str) {
        let st = self.categories.entry(category.to_string()).or_default();
        st.anomalies += 1;
        self.anomalies.push(json!({
            "kind": kind,
            "category": category,
            "case": name,
            "detail": detail
        }));
    }
}

struct Elfs {
    pool: Vec<u8>,
    verifier: Vec<u8>,
    registry: Vec<u8>,
    upload: Vec<u8>,
    noop: Vec<u8>,
}

struct DepositedNote {
    nk: Digest24,
    salt: Digest24,
    value: u32,
    pair_leaf: PairLeafWitness24,
    lane: u8,
    leaf_index: u64,
}

/// Prepared live state right before an ASQ2 payment (with staged proof and valid ixs),
/// ready to be cloned for hundreds of negative and fuzz tests.
struct PaymentFixture {
    label: String,
    native: bool,
    withdrawal: bool,
    fee: u32,
    world: LiteSVM,
    carrier_ix: Instruction,
    pool_ix: Instruction,
    direct_verifier_ix: Instruction,
    proof_key: Pubkey,
    staged_bytes: Vec<u8>,
    proof_bytes: Vec<u8>,
    afterstate_bytes: Vec<u8>,
    expiry_slot: u32,
    master_key: Pubkey,
    ckpt_key: Pubkey,
    lane_key: Pubkey,
    page_key: Pubkey,
    marker_key: Pubkey,
    vault_key: Pubkey,
    auth_key: Pubkey,
    reg_key: Pubkey,
    ent_key: Pubkey,
    dest_key: Pubkey,
    payout_key: Pubkey,
    src_token_key: Pubkey,
    lanes: [Pubkey; 8],
    protected: Vec<Pubkey>,
}

fn new_base_svm(elfs: &Elfs, slot: u64, cu_limit: u32) -> Result<LiteSVM> {
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = u64::from(cu_limit);
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(slot);
    s.add_program(
        addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        &elfs.noop,
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(POOL), &elfs.pool).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(VERIFIER), &elfs.verifier).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(REGISTRY), &elfs.registry).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(UPLOAD_PROG), &elfs.upload).map_err(|e| anyhow!("{e:?}"))?;
    Ok(s)
}

fn seed_immutable_registry(s: &mut LiteSVM, master_key: Pubkey) -> Result<(Pubkey, Pubkey)> {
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
    put(s, reg_key, REGISTRY, 10_000_000, reg_bytes.to_vec())?;
    put(s, ent_key, REGISTRY, 10_000_000, ent_bytes.to_vec())?;
    put(s, VCHECK, VERIFIER, 50_000_000, vec![0u8; 1768])?;
    Ok((reg_key, ent_key))
}

fn prove_or_load(
    cache_dir: &Path,
    tag: &str,
    stmt: &aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24,
    trace: &aspis_statement::pool_v1::f5w24_trace::Trace24,
) -> Result<Vec<u8>> {
    fs::create_dir_all(cache_dir)?;
    let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
    let cache_path = cache_dir.join(format!("{tag}-{}.bin", &stmt_sha[..16]));
    let proof = if cache_path.exists() {
        fs::read(&cache_path)?
    } else {
        let (p, _ranks, _attempt) = f5w24_prover::prove_f5w24_fixture_with_ranks(
            stmt,
            trace,
            Variant::S2,
            HOST_HASH,
            &[1u8; 32],
        )
        .map_err(|e| anyhow!("prove {tag}: {e:?}"))?;
        fs::write(&cache_path, &p)?;
        p
    };
    f5w24_one_tx::verify_unobserved(stmt, &proof, LegacyHashFn(HOST_HASH))
        .map_err(|e| anyhow!("host verify {tag}: {e:?}"))?;
    Ok(proof)
}

/// Stage a 66,220-byte buffer via the pinned `aspis_upload.so` program in LiteSVM
/// (allocate account owned by `UPLOAD_PROG` at `create_with_seed`, then write chunks
/// via signed `UPLOAD_WRITE_TAG` transactions).
fn stage_via_upload(
    s: &mut LiteSVM,
    rec: &mut Recorder,
    payer: &Keypair,
    seed: &str,
    payload: &[u8],
    label: &str,
) -> Result<Pubkey> {
    let base_pk = kp_pk(payer);
    let target = Pubkey::create_with_seed(&base_pk, seed, &UPLOAD_PROG)
        .map_err(|e| anyhow!("create_with_seed: {e:?}"))?;
    put(s, target, UPLOAD_PROG, 500_000_000, vec![0u8; payload.len()])?;
    // Upload in 900-byte chunks (realistic transaction size), recording first & last chunk CU.
    let chunk_size = 900usize;
    let mut off = 0usize;
    let mut max_chunk_cu = 0u64;
    let mut chunks = 0usize;
    while off < payload.len() {
        let end = (off + chunk_size).min(payload.len());
        let ix = make_upload_write_ix(target, base_pk, seed, off as u32, &payload[off..end]);
        s.expire_blockhash();
        let (cu, _, _) = send_signed_tx(s, &[ix], &[payer], STRICT_LIMIT)
            .map_err(|e| anyhow!("upload write {label} off={off}: {e}"))?;
        if cu > max_chunk_cu {
            max_chunk_cu = cu;
        }
        chunks += 1;
        off = end;
    }
    let got = s.get_account(&addr(target)).unwrap().data;
    ensure!(got == payload, "upload {label}: staged bytes mismatch");
    rec.record_pos(
        "valid_lifecycle_and_payments",
        &format!("upload_stage_{label}"),
        "aspis_upload",
        "Write",
        max_chunk_cu,
        json!({"chunks": chunks, "total_bytes": payload.len()}),
    );
    Ok(target)
}

/// Run a complete genesis SOL or SPL lifecycle (AS2I -> 9 AS2D -> AS2C -> 4 ASQ2 -> AS2C),
/// returning pre-payment PaymentFixtures for downstream robustness/fuzz tests and post-spend
/// worlds for nullifier-reuse tests.
struct LifecycleOutputs {
    fixtures: Vec<PaymentFixture>,
    post_spend_worlds: Vec<(String, LiteSVM, Instruction, Instruction, Vec<Pubkey>, Pubkey)>,
    after_ckpt_world: LiteSVM,
    init_world_empty: LiteSVM,
    master_key: Pubkey,
    lanes: [Pubkey; 8],
    vault_key: Pubkey,
    auth_key: Pubkey,
    ckpt0_key: Pubkey,
    src_token_key: Pubkey,
    init_ix: Instruction,
    deposit_ix: Instruction,
    ckpt_ix: Instruction,
    protected_all: Vec<Pubkey>,
}

fn run_lifecycle_and_capture(
    elfs: &Elfs,
    rec: &mut Recorder,
    cache_dir: &Path,
    payer: &Keypair,
    fee_payer: &Keypair,
    dep_auth: &Keypair,
    dest_kp: &Keypair,
    payout_kp: &Keypair,
    src_kp: &Keypair,
    native: bool,
    seed: u64,
) -> Result<LifecycleOutputs> {
    let asset_label = if native { "SOL" } else { "SPL" };
    let mut rng = LcgRng(seed);
    let payer_pk = kp_pk(payer);
    let fee_payer_pk = kp_pk(fee_payer);
    let dep_auth_pk = kp_pk(dep_auth);
    let dest_pk = kp_pk(dest_kp);
    let payout_pk = kp_pk(payout_kp);
    let src_token_pk = kp_pk(src_kp);

    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT };
    let token_prog = if native {
        NATIVE_SOL_TOKEN_PROGRAM_ID
    } else {
        LEGACY_SPL_TOKEN_PROGRAM_ID
    };
    let asset_id = if native { M31(1) } else { M31(77) };
    let unit: u64 = if native { 1_000_000 } else { 1_000 };

    let (master_key, _) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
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

    let mut s = new_base_svm(elfs, 150, NEG_LIMIT)?;
    put(&mut s, payer_pk, SYSTEM, 500_000_000_000, vec![])?;
    put(&mut s, fee_payer_pk, SYSTEM, 500_000_000_000, vec![])?;
    put(&mut s, dep_auth_pk, SYSTEM, 10_000_000, vec![])?;
    let (reg_key, ent_key) = seed_immutable_registry(&mut s, master_key)?;

    const NATIVE_EXT_INIT: u64 = 10_000_000;
    if native {
        put(&mut s, payout_pk, SYSTEM, NATIVE_EXT_INIT, vec![])?;
        put(&mut s, dest_pk, SYSTEM, NATIVE_EXT_INIT, vec![])?;
    } else {
        put(&mut s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6))?;
        put(&mut s, MINT_B, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6))?;
        put(&mut s, MINT_C, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(9))?;
        put(
            &mut s,
            src_token_pk,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT, dep_auth_pk, 50_000 * unit),
        )?;
        put(
            &mut s,
            payout_pk,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT, payer_pk, 17 * unit),
        )?;
        put(
            &mut s,
            dest_pk,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT, payer_pk, 23 * unit),
        )?;
    }

    let init_world_empty = s.clone();

    // AS2I Initialize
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
    let (init_cu, _, _) = send_signed_tx(&mut s, &[init_ix.clone()], &[payer], STRICT_LIMIT)
        .map_err(|e| anyhow!("{asset_label} AS2I: {e}"))?;
    rec.record_pos(
        "valid_lifecycle_and_payments",
        &format!("{asset_label}_AS2I"),
        "aspis_pool",
        "AS2I",
        init_cu,
        json!({"native": native}),
    );

    // AS2D Deposits (9 deposits: 4 spendable + remaining 5 lanes so every lane has page 0)
    let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();
    let mut do_deposit = |s: &mut LiteSVM,
                          lane_leaves: &mut [Vec<Digest24>; 8],
                          nk: Digest24,
                          lane_id: u8,
                          amount: u32,
                          label: &str|
     -> Result<(DepositedNote, Instruction)> {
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
                vec![payer],
            )
        } else {
            let mut accs = vec![
                meta(master_key, false, false),
                meta(lane_pk, false, true),
                meta(page0, false, true),
                meta(MINT, false, false),
                meta(src_token_pk, false, true),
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
                vec![payer, dep_auth],
            )
        };
        s.expire_blockhash();
        let (cu, _, _) = send_signed_tx(s, &[ix.clone()], &signers_vec, STRICT_LIMIT)
            .map_err(|e| anyhow!("{label}: {e}"))?;
        rec.record_pos(
            "valid_lifecycle_and_payments",
            label,
            "aspis_pool",
            "AS2D",
            cu,
            json!({"lane": lane_id, "leaf_index": expected_leaf_index, "amount": amount}),
        );
        let pair_leaf = PairLeafWitness24::single_output(cm).map_err(|_| anyhow!("pair_leaf"))?;
        lane_leaves[usize::from(lane_id)].push(pair_leaf.leaf_digest());
        Ok((
            DepositedNote {
                nk,
                salt,
                value: amount,
                pair_leaf,
                lane: lane_id,
                leaf_index: expected_leaf_index,
            },
            ix,
        ))
    };

    let shared_nk = rng.digest24();
    let mut spend_notes = Vec::with_capacity(4);
    for idx in 0..4usize {
        let nk = if idx < 2 { shared_nk } else { rng.digest24() };
        let lane_id = if idx < 2 { 0u8 } else { idx as u8 };
        let (note, _) = do_deposit(
            &mut s,
            &mut lane_leaves,
            nk,
            lane_id,
            1_000,
            &format!("{asset_label}_AS2D_spend_{idx}"),
        )?;
        spend_notes.push(note);
    }
    ensure!(spend_notes[0].salt != spend_notes[1].salt);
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
            &format!("{asset_label}_AS2D_lane_{target_lane}"),
        )?;
    }

    // AS2C Checkpoint 0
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
    let (ckpt0_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 0);
    let ckpt0_ix = make_ckpt_ix(ckpt0_key);
    s.expire_blockhash();
    let (ckpt0_cu, _, _) = send_signed_tx(&mut s, &[ckpt0_ix.clone()], &[payer], STRICT_LIMIT)
        .map_err(|e| anyhow!("{asset_label} AS2C 0: {e}"))?;
    rec.record_pos(
        "valid_lifecycle_and_payments",
        &format!("{asset_label}_AS2C_0"),
        "aspis_pool",
        "AS2C",
        ckpt0_cu,
        json!({"sequence": 0}),
    );
    let ckpt0 = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0_key)).unwrap().data)
        .map_err(|_| anyhow!("ckpt0 decode"))?;
    let ckpt0_lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
        PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data)
            .unwrap()
            .tree
            .root
    });
    ensure!(ckpt0.sequence == 0 && ckpt0.global_root == pair_forest_global_root_24(&ckpt0_lane_roots));

    // Build a template valid next-deposit instruction for lane 0 at next_leaf_index = 2
    let next_dep_owner = derive_owner_key_24(&rng.digest24());
    let next_dep_data = encode_pair_forest_deposit_w24_instruction(&next_dep_owner, 5, 0, 2)?.to_vec();
    let page0_lane0 = pool_v1_root_page_address(&POOL, &lanes[0], 0).0;
    let deposit_ix = if native {
        Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(master_key, false, false),
                meta(lanes[0], false, true),
                meta(page0_lane0, false, true),
                meta(payer_pk, true, true),
                meta(vault_key, false, true),
                meta(SYSTEM, false, false),
            ],
            data: next_dep_data,
        }
    } else {
        Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(master_key, false, false),
                meta(lanes[0], false, true),
                meta(page0_lane0, false, true),
                meta(MINT, false, false),
                meta(src_token_pk, false, true),
                meta(dep_auth_pk, true, false),
                meta(vault_key, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            ],
            data: next_dep_data,
        }
    };

    let after_ckpt_world = s.clone();
    let (ckpt1_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);

    // 4 ASQ2 Payments
    let expiry_slot = expiry_slot_after_24(150, DEFAULT_EXPIRY_WINDOW_SLOTS_24); // 300
    let specs = [
        (false, 0u32, "transfer-fee0"),
        (false, 37u32, "transfer-fee37"),
        (true, 0u32, "withdrawal-fee0"),
        (true, 37u32, "withdrawal-fee37"),
    ];
    let mut fixtures = Vec::new();
    let mut post_spend_worlds = Vec::new();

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
        let (marker_key, _) =
            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes)
                .map_err(|e| anyhow!("marker address: {e:?}"))?;

        let live_lane = PairForestLaneState24::decode(&s.get_account(&addr(lane_key)).unwrap().data)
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
        let fee_payout = if fee > 0 { payout_pk.to_bytes() } else { [0u8; 32] };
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
                destination_token_account: dest_pk.to_bytes(),
                change_commitment: note_commitment_24(
                    &chg_w.owner_key,
                    chg_w.value,
                    asset_id,
                    &change_salt,
                ),
                fee_amount: fee,
                fee_payout_token_account: fee_payout,
                delivery_digest,
                expiry_slot,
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
                expiry_slot,
            };
            build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, 0)
                .map_err(|_| anyhow!("ttrace"))?
        };

        let proof = prove_or_load(cache_dir, &format!("fuzz6-{case_name}"), &stmt, &trace)?;
        let afterstate_bytes = stmt.transition.candidate_afterstate.encode().to_vec();
        let mut staged_bytes = Vec::with_capacity(STAGED_BYTES);
        staged_bytes.extend_from_slice(&afterstate_bytes);
        staged_bytes.extend_from_slice(&proof);
        ensure!(staged_bytes.len() == STAGED_BYTES);

        // Stage the proof through the pinned `aspis_upload.so` program!
        let upload_seed = format!("p6-{asset_label}-{idx}");
        let proof_key = stage_via_upload(&mut s, rec, payer, &upload_seed, &staged_bytes, &case_name)?;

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
            meta(proof_key, false, false),
        ];
        if native {
            if withdrawal {
                accounts.extend([meta(vault_key, false, true), meta(dest_pk, false, true)]);
            } else if fee > 0 {
                accounts.push(meta(vault_key, false, true));
            }
            if fee > 0 {
                accounts.push(meta(payout_pk, false, true));
            }
        } else if withdrawal {
            accounts.extend([
                meta(MINT, false, false),
                meta(vault_key, false, true),
                meta(dest_pk, false, true),
                meta(auth_key, false, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            ]);
            if fee > 0 {
                accounts.push(meta(payout_pk, false, true));
            }
        } else if fee > 0 {
            accounts.extend([
                meta(MINT, false, false),
                meta(vault_key, false, true),
                meta(auth_key, false, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(payout_pk, false, true),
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
        let req_bytes = req.encode().map_err(|_| anyhow!("req enc"))?.to_vec();
        let mut ix_data = req_bytes.clone();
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
        let direct_verifier_ix = Instruction {
            program_id: addr(VERIFIER),
            accounts: vec![
                meta(proof_key, false, false),
                meta(master_key, false, false),
                meta(ckpt0_key, false, false),
                meta(lane_key, false, false),
                meta(reg_key, false, false),
                meta(ent_key, false, false),
                meta(VCHECK, false, false),
            ],
            data: req_bytes,
        };

        let mut protected = vec![
            master_key, ckpt0_key, lane_key, page_key, marker_key, vault_key, auth_key,
            reg_key, ent_key, proof_key, VCHECK, dest_pk, payout_pk,
        ];
        if !native {
            protected.push(MINT);
            protected.push(src_token_pk);
        }
        for l in lanes {
            if !protected.contains(&l) {
                protected.push(l);
            }
        }

        // Capture pre-spend fixture clone BEFORE settling!
        fixtures.push(PaymentFixture {
            label: case_name.clone(),
            native,
            withdrawal,
            fee,
            world: s.clone(),
            carrier_ix: carrier_ix.clone(),
            pool_ix: pool_ix.clone(),
            direct_verifier_ix,
            proof_key,
            staged_bytes,
            proof_bytes: proof.clone(),
            afterstate_bytes,
            expiry_slot,
            master_key,
            ckpt_key: ckpt0_key,
            lane_key,
            page_key,
            marker_key,
            vault_key,
            auth_key,
            reg_key,
            ent_key,
            dest_key: dest_pk,
            payout_key: payout_pk,
            src_token_key: src_token_pk,
            lanes,
            protected: protected.clone(),
        });

        // Settle the valid payment on the live world!
        let v_before = token_balance(&s, vault_key, native);
        let p_before = token_balance(&s, payout_pk, native);
        let d_before = token_balance(&s, dest_pk, native);
        s.expire_blockhash();
        let (cu, tx_bytes, ret_data) = send_signed_tx(
            &mut s,
            &[carrier_ix.clone(), pool_ix.clone()],
            &[payer],
            STRICT_LIMIT,
        )
        .map_err(|e| anyhow!("{case_name} settle: {e}"))?;

        // Conformance assertions on settled payment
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
        let wd_u = if withdrawal { u64::from(wd_amount) } else { 0 };
        ensure!(
            v_before - token_balance(&s, vault_key, native) == (wd_u + u64::from(fee)) * unit
                && token_balance(&s, payout_pk, native) - p_before == u64::from(fee) * unit
                && token_balance(&s, dest_pk, native) - d_before == wd_u * unit,
            "{case_name}: balance delta mismatch"
        );
        let lane_after = PairForestLaneState24::decode(&s.get_account(&addr(lane_key)).unwrap().data)
            .map_err(|_| anyhow!("lane decode"))?;
        ensure!(
            lane_after.tree.root == stmt.transition.candidate_afterstate.next_root
                && lane_after.tree.next_leaf_index == live_lane.tree.next_leaf_index + 1
        );
        let page_after = s.get_account(&addr(page_key)).unwrap().data;
        let filled_after = u16::from_le_bytes(page_after[56..58].try_into().unwrap());
        let expected_filled = (live_lane.tree.next_leaf_index + 2) as u16;
        ensure!(filled_after == expected_filled);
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

        rec.record_pos(
            "valid_lifecycle_and_payments",
            &format!("ASQ2_{case_name}"),
            "aspis_pool+verifier",
            "ASQ2",
            cu,
            json!({"tx_bytes": tx_bytes, "proof_bytes": proof.len(), "expiry_slot": expiry_slot}),
        );

        // Save post-spend world for nullifier-reuse tests BEFORE closing upload account!
        post_spend_worlds.push((
            case_name.clone(),
            s.clone(),
            carrier_ix,
            pool_ix,
            protected,
            marker_key,
        ));

        // Close upload account via pinned `aspis_upload.so` and check rent refund + zeroing!
        let close_ix = make_upload_close_ix(proof_key, payer_pk, &upload_seed);
        let payer_lamps_before = s.get_account(&addr(payer_pk)).unwrap().lamports;
        let target_lamps_before = s.get_account(&addr(proof_key)).unwrap().lamports;
        s.expire_blockhash();
        let (close_cu, _, _) = send_signed_tx(&mut s, &[close_ix], &[payer], STRICT_LIMIT)
            .map_err(|e| anyhow!("upload close {case_name}: {e}"))?;
        let target_after = s.get_account(&addr(proof_key));
        ensure!(
            target_after.as_ref().map(|a| a.lamports).unwrap_or(0) == 0,
            "upload close did not drain lamports"
        );
        let payer_lamps_after = s.get_account(&addr(payer_pk)).unwrap().lamports;
        ensure!(
            payer_lamps_after + 5_000 == payer_lamps_before + target_lamps_before,
            "upload close refund mismatch"
        );
        rec.record_pos(
            "valid_lifecycle_and_payments",
            &format!("upload_close_{case_name}"),
            "aspis_upload",
            "Close",
            close_cu,
            json!({}),
        );
    }

    // AS2C Checkpoint 1
    let ckpt1_ix = make_ckpt_ix(ckpt1_key);
    s.expire_blockhash();
    let (ckpt1_cu, _, _) = send_signed_tx(&mut s, &[ckpt1_ix.clone()], &[payer], STRICT_LIMIT)
        .map_err(|e| anyhow!("{asset_label} AS2C 1: {e}"))?;
    rec.record_pos(
        "valid_lifecycle_and_payments",
        &format!("{asset_label}_AS2C_1"),
        "aspis_pool",
        "AS2C",
        ckpt1_cu,
        json!({"sequence": 1}),
    );

    let mut protected_all = vec![
        master_key, ckpt0_key, ckpt1_key, vault_key, auth_key, reg_key, ent_key, VCHECK,
        dest_pk, payout_pk, page0_lane0,
    ];
    if !native {
        protected_all.push(MINT);
        protected_all.push(src_token_pk);
    }
    protected_all.extend_from_slice(&lanes);

    Ok(LifecycleOutputs {
        fixtures,
        post_spend_worlds,
        after_ckpt_world,
        init_world_empty,
        master_key,
        lanes,
        vault_key,
        auth_key,
        ckpt0_key,
        src_token_key: src_token_pk,
        init_ix,
        deposit_ix,
        ckpt_ix: ckpt1_ix,
        protected_all,
    })
}

/// Family 2: Truncated and malformed proof bytes + malformed instructions across Pool & Verifier.
fn run_truncated_and_malformed(
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    sol_wd: &PaymentFixture,
    payer: &Keypair,
) -> Result<()> {
    let cat = "truncated_and_malformed_proof";
    let mut prng = Xoshiro256::from_seed(FUZZ_SEED ^ 0x2222);

    // 2a. Systematic proof-account lengths (Pool ASQ2 and Direct Verifier ASQ2).
    let lengths: Vec<usize> = vec![
        0, 1, 4, 7, 8, 15, 16, 48, 847, 848, 849, 855, 856, 857, 863, 864,
        848 + OFF_SEMANTIC - 1,
        848 + OFF_SEMANTIC,
        848 + OFF_SEMANTIC + 31,
        848 + OFF_SEMANTIC + 32,
        848 + OFF_OOD - 1,
        848 + OFF_OOD,
        848 + OFF_INACTIVE,
        848 + OFF_ROUND0,
        848 + OFF_FOLDED_ROOT,
        848 + OFF_ROUND1,
        848 + OFF_FINAL,
        848 + OFF_OPENINGS,
        848 + OFF_OPENINGS + OPENING_BYTES,
        848 + OFF_NODES,
        848 + slot_offset(1),
        848 + slot_offset(2),
        848 + OFF_CERTIFICATE,
        848 + OFF_GEOMETRY,
        848 + PROOF_BYTES - 20,
        848 + PROOF_BYTES - 4,
        848 + PROOF_BYTES - 1,
        STAGED_BYTES + 1,
        STAGED_BYTES + 4,
        STAGED_BYTES + 32,
        STAGED_BYTES + 1024,
    ];
    for &len in &lengths {
        let mut buf = if len <= STAGED_BYTES {
            spl_wd.staged_bytes[..len].to_vec()
        } else {
            let mut b = spl_wd.staged_bytes.clone();
            b.resize(len, 0u8);
            b
        };
        // Pool path
        let mut w = spl_wd.world.clone();
        put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, buf.clone())?;
        rec.record_neg(
            cat,
            &format!("pool_proof_len_{len}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("staged proof account length {len} via Pool ASQ2"),
        )?;
        // Direct verifier path
        if len == STAGED_BYTES + 1 {
            buf[STAGED_BYTES] = 0x42;
        }
        let mut wv = spl_wd.world.clone();
        put(&mut wv, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, buf)?;
        rec.record_neg(
            cat,
            &format!("verifier_proof_len_{len}"),
            &mut wv,
            &[spl_wd.direct_verifier_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("staged proof account length {len} via Direct Verifier ASQ2"),
        )?;
    }

    // 2b. Malformed proof headers: magic bytes, variant tag, reserved zero bytes 9..16.
    for i in 0..8usize {
        let mut b = spl_wd.staged_bytes.clone();
        b[TREE_STATE_24_BYTES + i] ^= 0x01;
        let mut w = spl_wd.world.clone();
        put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
        rec.record_neg(
            cat,
            &format!("proof_header_magic_byte_{i}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("proof header magic byte {i} xor 0x01"),
        )?;
    }
    for bad_magic in [b"ASPIS5F4", b"ASPIS5BG", b"\0\0\0\0\0\0\0\0"] {
        let mut b = spl_wd.staged_bytes.clone();
        b[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + 8].copy_from_slice(bad_magic);
        let mut w = spl_wd.world.clone();
        put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
        rec.record_neg(
            cat,
            &format!("proof_header_magic_{}", sha_hex(bad_magic)[..8].to_string()),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            "proof header replaced with wrong magic",
        )?;
    }
    for vtag in [0u8, 1, 2, 3, 4, 0xff] {
        if vtag == Variant::S2.tag() {
            continue;
        }
        let mut b = spl_wd.staged_bytes.clone();
        b[TREE_STATE_24_BYTES + 8] = vtag;
        let mut w = spl_wd.world.clone();
        put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
        rec.record_neg(
            cat,
            &format!("proof_header_variant_{vtag}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("proof header variant byte set to {vtag}"),
        )?;
    }
    for r in 9..16usize {
        for val in [0x01u8, 0xff] {
            let mut b = spl_wd.staged_bytes.clone();
            b[TREE_STATE_24_BYTES + r] = val;
            let mut w = spl_wd.world.clone();
            put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
            rec.record_neg(
                cat,
                &format!("proof_header_reserved_{r}_{val:02x}"),
                &mut w,
                &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
                &[payer],
                &spl_wd.protected,
                &format!("proof header reserved byte {r} = 0x{val:02x}"),
            )?;
        }
    }

    // 2c. All-zero, all-0xff, and 8 random 66,220-byte staged buffers.
    for (label, fill) in [("all_zero", Some(0u8)), ("all_ff", Some(0xffu8))] {
        let b = vec![fill.unwrap(); STAGED_BYTES];
        let mut w = spl_wd.world.clone();
        put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
        rec.record_neg(
            cat,
            &format!("proof_buf_{label}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("66220-byte {label} staged proof buffer"),
        )?;
    }
    for k in 0..8usize {
        let mut b = vec![0u8; STAGED_BYTES];
        prng.fill_bytes(&mut b);
        if k >= 4 {
            // Keep valid afterstate + header magic/variant so it penetrates deeper into parser!
            b[..TREE_STATE_24_BYTES + HEADER_BYTES]
                .copy_from_slice(&spl_wd.staged_bytes[..TREE_STATE_24_BYTES + HEADER_BYTES]);
        }
        let mut w = spl_wd.world.clone();
        put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
        rec.record_neg(
            cat,
            &format!("proof_buf_random_{k}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("random 66220-byte buffer #{k}"),
        )?;
    }

    // 2d. Malformed semantic row record headers (wrong tag and wrong length) across rows 0..=27.
    let mut row_off = OFF_SEMANTIC + 32; // after c1_root
    let row_sizes: [(u8, usize); 28] = core::array::from_fn(|r| {
        let sz = match r {
            0..=3 | 5..=15 => 0,
            4 => 32,
            16 => F_BYTES,
            17..=26 => 27 * F_BYTES,
            27 => 4 * 30 * F_BYTES,
            _ => unreachable!(),
        };
        (r as u8, sz)
    });
    for (row, sz) in row_sizes {
        if matches!(row, 0 | 3 | 4 | 5 | 15 | 16 | 17 | 21 | 26 | 27) {
            // Wrong tag byte
            let mut b = spl_wd.staged_bytes.clone();
            b[TREE_STATE_24_BYTES + row_off] ^= 1;
            let mut w = spl_wd.world.clone();
            put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
            rec.record_neg(
                cat,
                &format!("semantic_row{row}_bad_tag"),
                &mut w,
                &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
                &[payer],
                &spl_wd.protected,
                &format!("semantic row {row} header tag xor 1 at proof offset {row_off}"),
            )?;
            // Wrong length field
            let mut b2 = spl_wd.staged_bytes.clone();
            b2[TREE_STATE_24_BYTES + row_off + 1] ^= 1;
            let mut w2 = spl_wd.world.clone();
            put(&mut w2, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b2)?;
            rec.record_neg(
                cat,
                &format!("semantic_row{row}_bad_len"),
                &mut w2,
                &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
                &[payer],
                &spl_wd.protected,
                &format!("semantic row {row} header len xor 1 at proof offset {}", row_off + 1),
            )?;
        }
        row_off += 5 + sz;
    }
    ensure!(row_off == OFF_OOD, "semantic row walk mismatch: {row_off} != {OFF_OOD}");

    // 2e. Malformed Pool ASQ2 instruction data lengths (including 429B missing the required 4-byte bump hints),
    // malformed AS2I/AS2D/AS2C instruction data, retired opcodes, bump hints, and malformed Verifier tags.
    for len in [0usize, 1, 2, 3, 4, 16, 113, 428, 429, 430, 431, 432, 434, 435, 512] {
        let mut ix = spl_wd.pool_ix.clone();
        if len < ix.data.len() {
            ix.data.truncate(len);
        } else {
            ix.data.resize(len, 0u8);
        }
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("pool_asq2_ix_len_{len}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), ix],
            &[payer],
            &spl_wd.protected,
            &format!("Pool ASQ2 instruction data length {len}"),
        )?;
    }
    // Check bump-hint bytes [429..433] (page_bump, reserved_zero, hint_vault_auth, hint_vault).
    for (idx, desc) in [(0usize, "page_bump"), (1, "reserved_zero"), (2, "vault_auth_bump"), (3, "vault_bump")] {
        let mut ix = spl_wd.pool_ix.clone();
        ix.data[429 + idx] ^= 1;
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("pool_asq2_hint_{desc}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), ix],
            &[payer],
            &spl_wd.protected,
            &format!("Pool ASQ2 bump hint byte {idx} ({desc}) xor 1"),
        )?;
    }
    // Retired width-8 instructions on Pool & Verifier + bad tags.
    for magic in [b"AS8I", b"AS8C", b"AS8D", b"ASQ8", b"ASQ1", b"AS2X", b"ASF8"] {
        let mut ix = sol_wd.pool_ix.clone();
        ix.data[..4].copy_from_slice(magic);
        let mut w = sol_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("pool_retired_or_bad_magic_{}", core::str::from_utf8(magic).unwrap()),
            &mut w,
            &[sol_wd.carrier_ix.clone(), ix],
            &[payer],
            &sol_wd.protected,
            &format!("Pool instruction magic {:?}", core::str::from_utf8(magic).unwrap()),
        )?;
    }
    let verifier_bad_payloads: Vec<(&str, Vec<u8>)> = vec![
        ("empty", vec![]),
        ("len1_0", vec![0]),
        ("retired_3_10", vec![3, 10]),
        ("retired_3_11", vec![3, 11]),
        ("retired_asq8", [b"ASQ8".as_slice(), &[0u8; 425]].concat()),
        ("tag1", vec![1, 0, 0]),
        ("tag2", vec![2, 0, 0]),
        ("tag4", vec![4, 0, 0]),
        ("tag5", vec![5, 0, 0]),
        ("tag6", vec![6, 1, b'x']),
        ("close_ckpt_trunc1", vec![7]),
        ("close_ckpt_len0", vec![7, 0]),
        ("close_ckpt_short", vec![7, 3, b'a', b'b']),
        ("close_ckpt_long", vec![7, 1, b'a', b'b']),
        ("close_ckpt_len33", [&[7u8, 33][..], &[b'a'; 33]].concat()),
        ("close_ckpt_bad_utf8", vec![7, 2, 0xff, 0xfe]),
        ("asq2_short_428", spl_wd.direct_verifier_ix.data[..428].to_vec()),
        ("asq2_long_430", [spl_wd.direct_verifier_ix.data.as_slice(), &[0u8]].concat()),
    ];
    for (lbl, data) in verifier_bad_payloads {
        let mut ix = spl_wd.direct_verifier_ix.clone();
        ix.data = data;
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("verifier_bad_ix_{lbl}"),
            &mut w,
            &[ix],
            &[payer],
            &spl_wd.protected,
            &format!("Direct verifier malformed instruction {lbl}"),
        )?;
    }
    Ok(())
}

/// Family 3: Single-bit changes at EVERY section and sub-section boundary of the
/// 66,220-byte staged account (848 B afterstate + 65,372 B proof), on both Withdrawal
/// and PrivateTransfer statements.
fn run_section_boundary_bitflips(
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    spl_tr: &PaymentFixture,
    payer: &Keypair,
) -> Result<()> {
    let cat = "section_boundary_bitflips";
    // Build list of (label, absolute_offset_in_staged_account).
    let mut sites: Vec<(String, usize)> = Vec::new();
    let p0 = TREE_STATE_24_BYTES; // 848

    // Candidate afterstate (0..848)
    for (lbl, off) in [
        ("afterstate_start", 0usize),
        ("afterstate_seq_end", 7),
        ("afterstate_root_start", 8),
        ("afterstate_root_end", 47),
        ("afterstate_frontier0_start", 48),
        ("afterstate_frontier0_end", 87),
        ("afterstate_frontier10_start", 448),
        ("afterstate_frontier19_start", 808),
        ("afterstate_end", 847),
    ] {
        sites.push((lbl.to_string(), off));
    }

    // Proof header (0..16)
    for (lbl, off) in [
        ("hdr_start", OFF_HEADER),
        ("hdr_magic_end", OFF_HEADER + 7),
        ("hdr_variant", OFF_HEADER + 8),
        ("hdr_res_start", OFF_HEADER + 9),
        ("hdr_end", OFF_HEADER + HEADER_BYTES - 1),
    ] {
        sites.push((lbl.to_string(), p0 + off));
    }

    // Semantic section (16..8040): c1_root + rows 0..=27
    sites.push(("sem_c1_root_start".into(), p0 + OFF_SEMANTIC));
    sites.push(("sem_c1_root_end".into(), p0 + OFF_SEMANTIC + 31));
    let mut r_off = OFF_SEMANTIC + 32;
    for r in 0..=27u8 {
        let sz = match r {
            0..=3 | 5..=15 => 0,
            4 => 32,
            16 => F_BYTES,
            17..=26 => 27 * F_BYTES,
            27 => 4 * 30 * F_BYTES,
            _ => unreachable!(),
        };
        if matches!(r, 0 | 3 | 4 | 5 | 15 | 16) || (17..=27).contains(&r) {
            sites.push((format!("sem_row{r}_hdr_start"), p0 + r_off));
            sites.push((format!("sem_row{r}_hdr_end"), p0 + r_off + 4));
            if sz > 0 {
                sites.push((format!("sem_row{r}_pay_start"), p0 + r_off + 5));
                sites.push((format!("sem_row{r}_pay_end"), p0 + r_off + 5 + sz - 1));
            }
        }
        r_off += 5 + sz;
    }
    ensure!(r_off == OFF_OOD);

    // OOD endpoints (ep0, ep1, y2), Inactive, Round0, FoldedRoot, Round1, Final
    for (lbl, off) in [
        ("ood_ep0_start", OFF_OOD),
        ("ood_ep0_end", OFF_OOD + 600 - 1),
        ("ood_ep1_start", OFF_OOD + 600),
        ("ood_ep1_end", OFF_OOD + 1200 - 1),
        ("ood_y2_start", OFF_OOD + 1200),
        ("ood_y2_end", OFF_OOD + OOD_ENDPOINTS_BYTES - 1),
        ("inactive_start", OFF_INACTIVE),
        ("inactive_end", OFF_INACTIVE + INACTIVE_BYTES - 1),
        ("round0_start", OFF_ROUND0),
        ("round0_end", OFF_ROUND0 + ROUND_BYTES - 1),
        ("folded_root_start", OFF_FOLDED_ROOT),
        ("folded_root_end", OFF_FOLDED_ROOT + FOLDED_ROOT_BYTES - 1),
        ("round1_start", OFF_ROUND1),
        ("round1_end", OFF_ROUND1 + ROUND_BYTES - 1),
        ("final_start", OFF_FINAL),
        ("final_mid", OFF_FINAL + FINAL_BYTES / 2),
        ("final_end", OFF_FINAL + FINAL_BYTES - 1),
    ] {
        sites.push((lbl.to_string(), p0 + off));
    }

    // Openings: queries 0, 10, and 20 — every sub-section boundary
    for qi in [0usize, QUERIES / 2, QUERIES - 1] {
        let qbase = OFF_OPENINGS + qi * OPENING_BYTES;
        for (sub, rel) in [
            ("c1_leaf_start", 0usize),
            ("c1_leaf_end", C1_LEAF_BYTES - 1),
            ("c2_leaf_start", C1_LEAF_BYTES),
            ("c2_leaf_end", C1_LEAF_BYTES + C2_LEAF_BYTES - 1),
            ("c1_salt_start", C1_LEAF_BYTES + C2_LEAF_BYTES),
            ("c1_salt_end", C1_LEAF_BYTES + C2_LEAF_BYTES + 31),
            ("c2_salt_start", C1_LEAF_BYTES + C2_LEAF_BYTES + 32),
            ("c2_salt_end", C1_LEAF_BYTES + C2_LEAF_BYTES + 63),
            ("folded_leaf_start", C1_LEAF_BYTES + C2_LEAF_BYTES + 64),
            ("folded_leaf_end", C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES - 1),
            ("folded_salt_start", C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES),
            ("folded_salt_end", OPENING_BYTES - 1),
        ] {
            sites.push((format!("open_q{qi}_{sub}"), p0 + qbase + rel));
        }
    }

    // Merkle sibling nodes: all 3 slots (first active, active/unused boundary, and last unused byte!)
    for slot in 0..3usize {
        let base = slot_offset(slot);
        let count = SLOT_NODES[slot];
        let mut active = 0usize;
        for j in 0..count {
            let chunk = &spl_wd.proof_bytes[base + j * 32..base + (j + 1) * 32];
            if chunk.iter().any(|&x| x != 0) {
                active = j + 1;
            }
        }
        sites.push((format!("nodes_s{slot}_start"), p0 + base));
        sites.push((format!("nodes_s{slot}_sib0_end"), p0 + base + 31));
        if active > 0 && active < count {
            sites.push((format!("nodes_s{slot}_last_active_end"), p0 + base + active * 32 - 1));
            sites.push((format!("nodes_s{slot}_first_unused_start"), p0 + base + active * 32));
        }
        sites.push((format!("nodes_s{slot}_end"), p0 + base + count * 32 - 1));
    }

    // Certificate (6 rounds of 2*G = 80 bytes each)
    for r in 0..6usize {
        let rbase = OFF_CERTIFICATE + r * (2 * G_BYTES);
        sites.push((format!("cert_r{r}_start"), p0 + rbase));
        sites.push((format!("cert_r{r}_end"), p0 + rbase + 2 * G_BYTES - 1));
    }

    // Geometry hints (21 queries * 20 bytes)
    for qi in [0usize, QUERIES / 2, QUERIES - 1] {
        let gbase = OFF_GEOMETRY + qi * 20;
        sites.push((format!("geom_q{qi}_start"), p0 + gbase));
        sites.push((format!("geom_q{qi}_end"), p0 + gbase + 19));
    }

    for (lbl, abs_off) in sites {
        for (bit_lbl, mask) in [("lsb", 0x01u8), ("msb", 0x80u8)] {
            let mut b = spl_wd.staged_bytes.clone();
            b[abs_off] ^= mask;
            let mut w = spl_wd.world.clone();
            put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
            rec.record_neg(
                cat,
                &format!("{lbl}_{bit_lbl}"),
                &mut w,
                &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
                &[payer],
                &spl_wd.protected,
                &format!("staged_bytes[{abs_off}] ^= 0x{mask:02x} ({lbl})"),
            )?;
        }
    }

    // Also verify every major section boundary on the PrivateTransfer fixture (`spl_tr`)!
    let tr_sites: [(&str, usize); 28] = [
        ("tr_afterstate_start", 0),
        ("tr_afterstate_end", 847),
        ("tr_hdr_start", p0 + OFF_HEADER),
        ("tr_hdr_end", p0 + OFF_HEADER + HEADER_BYTES - 1),
        ("tr_sem_start", p0 + OFF_SEMANTIC),
        ("tr_sem_end", p0 + OFF_OOD - 1),
        ("tr_ood_start", p0 + OFF_OOD),
        ("tr_ood_end", p0 + OFF_INACTIVE - 1),
        ("tr_inactive_start", p0 + OFF_INACTIVE),
        ("tr_inactive_end", p0 + OFF_ROUND0 - 1),
        ("tr_round0_start", p0 + OFF_ROUND0),
        ("tr_round0_end", p0 + OFF_FOLDED_ROOT - 1),
        ("tr_folded_root_start", p0 + OFF_FOLDED_ROOT),
        ("tr_folded_root_end", p0 + OFF_ROUND1 - 1),
        ("tr_round1_start", p0 + OFF_ROUND1),
        ("tr_round1_end", p0 + OFF_FINAL - 1),
        ("tr_final_start", p0 + OFF_FINAL),
        ("tr_final_end", p0 + OFF_OPENINGS - 1),
        ("tr_openings_start", p0 + OFF_OPENINGS),
        ("tr_openings_end", p0 + OFF_NODES - 1),
        ("tr_nodes_s0_start", p0 + slot_offset(0)),
        ("tr_nodes_s1_start", p0 + slot_offset(1)),
        ("tr_nodes_s2_start", p0 + slot_offset(2)),
        ("tr_nodes_end", p0 + OFF_CERTIFICATE - 1),
        ("tr_cert_start", p0 + OFF_CERTIFICATE),
        ("tr_cert_end", p0 + OFF_GEOMETRY - 1),
        ("tr_geom_start", p0 + OFF_GEOMETRY),
        ("tr_geom_end", p0 + PROOF_BYTES - 1),
    ];
    for (lbl, abs_off) in tr_sites {
        for (bit_lbl, mask) in [("lsb", 0x01u8), ("msb", 0x80u8)] {
            let mut b = spl_tr.staged_bytes.clone();
            b[abs_off] ^= mask;
            let mut w = spl_tr.world.clone();
            put(&mut w, spl_tr.proof_key, UPLOAD_PROG, 500_000_000, b)?;
            rec.record_neg(
                cat,
                &format!("{lbl}_{bit_lbl}"),
                &mut w,
                &[spl_tr.carrier_ix.clone(), spl_tr.pool_ix.clone()],
                &[payer],
                &spl_tr.protected,
                &format!("transfer staged_bytes[{abs_off}] ^= 0x{mask:02x} ({lbl})"),
            )?;
        }
    }
    Ok(())
}

/// Family 4: Field elements outside canonical range (`>= P = 2^31 - 1`) in every section
/// of proof, afterstate, payment statement, AS2D deposit, and AS2I initialize.
fn run_non_canonical_fields(
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    spl_tr: &PaymentFixture,
    spl_life: &LifecycleOutputs,
    payer: &Keypair,
    dep_auth: &Keypair,
) -> Result<()> {
    let cat = "non_canonical_field_elements";
    let bad_vals: [(&str, u32); 4] = [
        ("P", P),
        ("P_plus_1", P + 1),
        ("u32_max_minus_1", u32::MAX - 1),
        ("u32_max", u32::MAX),
    ];
    let p0 = TREE_STATE_24_BYTES;

    // 4a. Staged proof & afterstate field-element sites
    let mut staged_word_sites: Vec<(&str, usize)> = vec![
        ("afterstate_root_limb0", 8),
        ("afterstate_root_limb9", 8 + 36),
        ("afterstate_frontier0_limb0", 48),
        ("afterstate_frontier19_limb9", 48 + 19 * 40 + 36),
        ("sem_mask_sum_limb0", p0 + OFF_SEMANTIC + 32 + 4 * 5 + 37 + 11 * 5 + 5),
        ("sem_round0_coeff0_limb0", p0 + OFF_SEMANTIC + 32 + 4 * 5 + 37 + 11 * 5 + 25 + 5),
        ("sem_round9_last_limb", p0 + OFF_SEMANTIC + 32 + 4 * 5 + 37 + 11 * 5 + 25 + 10 * 545 - 4),
        ("sem_row27_claim0_limb0", p0 + OFF_OOD - 2400),
        ("sem_row27_last_limb", p0 + OFF_OOD - 4),
        ("ood_ep0_limb0", p0 + OFF_OOD),
        ("ood_ep1_limb0", p0 + OFF_OOD + 600),
        ("ood_y2_last_4b_tail", p0 + OFF_INACTIVE - 4),
        ("inactive_limb0", p0 + OFF_INACTIVE),
        ("inactive_limb9", p0 + OFF_INACTIVE + 36),
        ("round0_limb0", p0 + OFF_ROUND0),
        ("round0_last_limb", p0 + OFF_FOLDED_ROOT - 4),
        ("round1_limb0", p0 + OFF_ROUND1),
        ("final_limb0", p0 + OFF_FINAL),
        ("final_last_limb", p0 + OFF_OPENINGS - 4),
        ("open_q0_c1_base0", p0 + OFF_OPENINGS),
        ("open_q0_c1_ext_limb0", p0 + OFF_OPENINGS + 27 * 4),
        ("open_q0_c2_limb0", p0 + OFF_OPENINGS + C1_LEAF_BYTES),
        ("open_q0_folded_limb0", p0 + OFF_OPENINGS + C1_LEAF_BYTES + C2_LEAF_BYTES + 64),
        ("open_q20_c1_base0", p0 + OFF_OPENINGS + (QUERIES - 1) * OPENING_BYTES),
        ("open_q20_folded_last", p0 + OFF_OPENINGS + (QUERIES - 1) * OPENING_BYTES + C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES - 4),
        ("cert_r0_limb0", p0 + OFF_CERTIFICATE),
        ("cert_r5_last_limb", p0 + OFF_GEOMETRY - 4),
        ("geom_q0_inv0", p0 + OFF_GEOMETRY),
        ("geom_q0_inv4", p0 + OFF_GEOMETRY + 16),
        ("geom_q20_inv4", p0 + OFF_GEOMETRY + (QUERIES - 1) * 20 + 16),
    ];
    for (site_lbl, abs_off) in staged_word_sites.drain(..) {
        for &(val_lbl, bad_u32) in &bad_vals {
            let mut b = spl_wd.staged_bytes.clone();
            b[abs_off..abs_off + 4].copy_from_slice(&bad_u32.to_le_bytes());
            let mut w = spl_wd.world.clone();
            put(&mut w, spl_wd.proof_key, UPLOAD_PROG, 500_000_000, b)?;
            rec.record_neg(
                cat,
                &format!("staged_{site_lbl}_{val_lbl}"),
                &mut w,
                &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
                &[payer],
                &spl_wd.protected,
                &format!("staged_bytes[{abs_off}..+4] = {bad_u32} ({val_lbl})"),
            )?;
        }
    }

    // 4b. PaymentPublic24 statement limbs inside ASQ2 instruction data (base offset 113)
    let stmt_base = 113usize;
    let wd_sites: [(&str, usize); 7] = [
        ("asset_id", stmt_base + 80),
        ("anchor_root_limb0", stmt_base + 84),
        ("anchor_root_limb9", stmt_base + 120),
        ("nullifier_limb0", stmt_base + 124),
        ("nullifier_limb9", stmt_base + 160),
        ("change_cm_limb0", stmt_base + 204),
        ("change_cm_limb9", stmt_base + 240),
    ];
    for (site_lbl, off) in wd_sites {
        for &(val_lbl, bad_u32) in &bad_vals {
            let mut ix = spl_wd.pool_ix.clone();
            ix.data[off..off + 4].copy_from_slice(&bad_u32.to_le_bytes());
            let mut w = spl_wd.world.clone();
            rec.record_neg(
                cat,
                &format!("asq2_wd_{site_lbl}_{val_lbl}"),
                &mut w,
                &[spl_wd.carrier_ix.clone(), ix],
                &[payer],
                &spl_wd.protected,
                &format!("ASQ2 withdrawal ix.data[{off}..+4] = {bad_u32}"),
            )?;
        }
    }
    // Withdrawal amount & fee bounds (0, VALUE_LIMIT, P, u32::MAX) + nonzero pad [200..204]
    for (lbl, off, val) in [
        ("wd_amount_zero", stmt_base + 164, 0u32),
        ("wd_amount_value_limit", stmt_base + 164, VALUE_LIMIT),
        ("wd_amount_P", stmt_base + 164, P),
        ("wd_amount_u32_max", stmt_base + 164, u32::MAX),
        ("wd_fee_value_limit", stmt_base + 244, VALUE_LIMIT),
        ("wd_fee_P", stmt_base + 244, P),
        ("wd_pad_nonzero", stmt_base + 200, 1u32),
    ] {
        let mut ix = spl_wd.pool_ix.clone();
        ix.data[off..off + 4].copy_from_slice(&val.to_le_bytes());
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("asq2_{lbl}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), ix],
            &[payer],
            &spl_wd.protected,
            &format!("ASQ2 withdrawal ix.data[{off}..+4] = {val}"),
        )?;
    }
    // Transfer recipient_commitment limbs
    for (site_lbl, off) in [
        ("rec_cm_limb0", stmt_base + 164),
        ("rec_cm_limb9", stmt_base + 200),
    ] {
        for &(val_lbl, bad_u32) in &bad_vals {
            let mut ix = spl_tr.pool_ix.clone();
            ix.data[off..off + 4].copy_from_slice(&bad_u32.to_le_bytes());
            let mut w = spl_tr.world.clone();
            rec.record_neg(
                cat,
                &format!("asq2_tr_{site_lbl}_{val_lbl}"),
                &mut w,
                &[spl_tr.carrier_ix.clone(), ix],
                &[payer],
                &spl_tr.protected,
                &format!("ASQ2 transfer ix.data[{off}..+4] = {bad_u32}"),
            )?;
        }
    }

    // 4c. AS2D deposit owner limbs (bytes 8..48), amount (bytes 48..52), lane_id (byte 52), leaf_idx (56..64)
    for (lbl, off, bad_u32) in [
        ("owner_limb0_P", 8usize, P),
        ("owner_limb0_P1", 8, P + 1),
        ("owner_limb5_max", 28, u32::MAX),
        ("owner_limb9_P", 44, P),
        ("amount_zero", 48, 0),
        ("amount_value_limit", 48, VALUE_LIMIT),
        ("amount_P", 48, P),
        ("amount_max", 48, u32::MAX),
    ] {
        let mut ix = spl_life.deposit_ix.clone();
        ix.data[off..off + 4].copy_from_slice(&bad_u32.to_le_bytes());
        let mut w = spl_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            &format!("as2d_{lbl}"),
            &mut w,
            &[ix],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &format!("AS2D ix.data[{off}..+4] = {bad_u32}"),
        )?;
    }
    for (lbl, lane_val, leaf_val) in [
        ("lane_8", 8u8, 2u64),
        ("lane_255", 255u8, 2u64),
        ("leaf_capacity", 0u8, PAIR_CAPACITY_24),
        ("leaf_u64_max", 0u8, u64::MAX),
    ] {
        let mut ix = spl_life.deposit_ix.clone();
        ix.data[52] = lane_val;
        ix.data[56..64].copy_from_slice(&leaf_val.to_le_bytes());
        let mut w = spl_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            &format!("as2d_{lbl}"),
            &mut w,
            &[ix],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &format!("AS2D lane_id={lane_val} leaf_index={leaf_val}"),
        )?;
    }

    // 4d. AS2I initialize asset_id >= P (INITIALIZE_ASSET_ID_OFFSET = 40..44)
    for &(val_lbl, bad_u32) in &bad_vals {
        let mut ix = spl_life.init_ix.clone();
        ensure!(&ix.data[..4] == b"AS2I" && u32::from_le_bytes(ix.data[40..44].try_into().unwrap()) == 77);
        ix.data[40..44].copy_from_slice(&bad_u32.to_le_bytes());
        let mut w = spl_life.init_world_empty.clone();
        rec.record_neg(
            cat,
            &format!("as2i_asset_id_{val_lbl}"),
            &mut w,
            &[ix],
            &[payer],
            &spl_life.protected_all,
            &format!("AS2I asset_id = {bad_u32}"),
        )?;
    }

    // 4e. Non-canonical M31 (>= P) injected into on-chain lane (tree.root, frontier[0]) and checkpoint (global_root)
    for &(val_lbl, bad_u32) in &bad_vals {
        // Lane account: header = 80 B, next_leaf_index = 8 B -> tree.root at 88..128, frontier[0] at 128..168
        for (lbl, off) in [("lane_root_limb0", 88usize), ("lane_frontier0_limb0", 128usize)] {
            let mut w = spl_wd.world.clone();
            let mut acc = w.get_account(&addr(spl_wd.lane_key)).unwrap();
            acc.data[off..off + 4].copy_from_slice(&bad_u32.to_le_bytes());
            w.set_account(addr(spl_wd.lane_key), acc).map_err(|e| anyhow!("{e:?}"))?;
            rec.record_neg(
                cat,
                &format!("acct_{lbl}_{val_lbl}"),
                &mut w,
                &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
                &[payer],
                &spl_wd.protected,
                &format!("on-chain lane account [{off}..+4] = {bad_u32}"),
            )?;
        }
        // Checkpoint account: magic(8) + master(32) + domain(32) + seq(8) = 80 -> global_root at 80..120
        let mut w = spl_wd.world.clone();
        let mut acc = w.get_account(&addr(spl_wd.ckpt_key)).unwrap();
        acc.data[80..84].copy_from_slice(&bad_u32.to_le_bytes());
        w.set_account(addr(spl_wd.ckpt_key), acc).map_err(|e| anyhow!("{e:?}"))?;
        rec.record_neg(
            cat,
            &format!("acct_ckpt_root_limb0_{val_lbl}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("on-chain checkpoint global_root[0] = {bad_u32}"),
        )?;
    }
    Ok(())
}

/// Family 5: Wrong account order, wrong owner, missing/extra signer flags, flipped writable flags.
fn run_account_order_owner_signer_writable(
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    sol_wd: &PaymentFixture,
    spl_life: &LifecycleOutputs,
    sol_life: &LifecycleOutputs,
    payer: &Keypair,
    fee_payer: &Keypair,
    dep_auth: &Keypair,
    dest_kp: &Keypair,
    payout_kp: &Keypair,
    src_kp: &Keypair,
) -> Result<()> {
    let cat = "account_order_owner_signer_writable";

    // 5a. Adjacent swaps on SPL ASQ2 (19 accounts), SOL ASQ2 (16 accounts), Direct Verifier (7), AS2I, AS2D, AS2C.
    for (prefix, fix) in [("spl_asq2", spl_wd), ("sol_asq2", sol_wd)] {
        let n = fix.pool_ix.accounts.len();
        for i in 0..n - 1 {
            let mut ix = fix.pool_ix.clone();
            ix.accounts.swap(i, i + 1);
            let mut w = fix.world.clone();
            rec.record_neg(
                cat,
                &format!("{prefix}_swap_{i}_{}", i + 1),
                &mut w,
                &[fix.carrier_ix.clone(), ix],
                &[payer],
                &fix.protected,
                &format!("{prefix} accounts swapped ({i}, {})", i + 1),
            )?;
        }
    }
    // Key cross-role swaps on SPL ASQ2
    for (lbl, i, j) in [
        ("master_lane", 0usize, 2usize),
        ("lane_page", 2, 3),
        ("reg_entry", 7, 8),
        ("vault_dest", 12, 13),
        ("dest_payout", 13, 16),
        ("vault_payout", 12, 16),
        ("proof_vcheck", 10, 17),
    ] {
        let mut ix = spl_wd.pool_ix.clone();
        ix.accounts.swap(i, j);
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("spl_asq2_xswap_{lbl}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), ix],
            &[payer],
            &spl_wd.protected,
            &format!("SPL ASQ2 cross-role swap {lbl} ({i}, {j})"),
        )?;
    }
    // Direct verifier 7 accounts adjacent swaps
    for i in 0..spl_wd.direct_verifier_ix.accounts.len() - 1 {
        let mut ix = spl_wd.direct_verifier_ix.clone();
        ix.accounts.swap(i, i + 1);
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("verifier_asq2_swap_{i}_{}", i + 1),
            &mut w,
            &[ix],
            &[payer],
            &spl_wd.protected,
            &format!("Direct verifier accounts swapped ({i}, {})", i + 1),
        )?;
    }
    // AS2I, AS2D, AS2C adjacent swaps
    for i in 0..spl_life.init_ix.accounts.len() - 1 {
        let mut ix = spl_life.init_ix.clone();
        ix.accounts.swap(i, i + 1);
        let mut w = spl_life.init_world_empty.clone();
        rec.record_neg(
            cat,
            &format!("spl_as2i_swap_{i}_{}", i + 1),
            &mut w,
            &[ix],
            &[payer],
            &spl_life.protected_all,
            &format!("SPL AS2I accounts swapped ({i}, {})", i + 1),
        )?;
    }
    for i in 0..spl_life.deposit_ix.accounts.len() - 1 {
        let mut ix = spl_life.deposit_ix.clone();
        ix.accounts.swap(i, i + 1);
        let mut w = spl_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            &format!("spl_as2d_swap_{i}_{}", i + 1),
            &mut w,
            &[ix],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &format!("SPL AS2D accounts swapped ({i}, {})", i + 1),
        )?;
    }
    for i in 0..sol_life.ckpt_ix.accounts.len() - 1 {
        let mut ix = sol_life.ckpt_ix.clone();
        ix.accounts.swap(i, i + 1);
        let mut w = sol_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            &format!("sol_as2c_swap_{i}_{}", i + 1),
            &mut w,
            &[ix],
            &[payer],
            &sol_life.protected_all,
            &format!("SOL AS2C accounts swapped ({i}, {})", i + 1),
        )?;
    }

    // 5b. Wrong account owner for every on-chain account in SPL ASQ2, SOL ASQ2, SPL AS2D, Direct Verifier.
    let spl_owner_targets: Vec<(&str, Pubkey, Pubkey)> = vec![
        ("master", spl_wd.master_key, FOREIGN_PROG),
        ("master_sys", spl_wd.master_key, SYSTEM),
        ("ckpt", spl_wd.ckpt_key, FOREIGN_PROG),
        ("lane", spl_wd.lane_key, FOREIGN_PROG),
        ("page", spl_wd.page_key, FOREIGN_PROG),
        ("reg", spl_wd.reg_key, POOL),
        ("ent", spl_wd.ent_key, POOL),
        ("mint", MINT, FOREIGN_PROG),
        ("vault", spl_wd.vault_key, FOREIGN_PROG),
        ("dest", spl_wd.dest_key, FOREIGN_PROG),
        ("payout", spl_wd.payout_key, FOREIGN_PROG),
        ("auth", spl_wd.auth_key, POOL),
        ("vcheck", VCHECK, FOREIGN_PROG),
    ];
    for (lbl, key, bad_owner) in spl_owner_targets {
        let mut w = spl_wd.world.clone();
        let mut acc = w.get_account(&addr(key)).unwrap_or(Account {
            lamports: 10_000_000,
            data: vec![],
            owner: addr(SYSTEM),
            executable: false,
            rent_epoch: 0,
        });
        acc.owner = addr(bad_owner);
        w.set_account(addr(key), acc).map_err(|e| anyhow!("{e:?}"))?;
        rec.record_neg(
            cat,
            &format!("spl_asq2_wrong_owner_{lbl}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("SPL ASQ2 account {lbl} owner changed to {bad_owner}"),
        )?;
    }
    // SOL vault/dest/payout wrong owners
    for (lbl, key, bad_owner) in [
        ("sol_vault", sol_wd.vault_key, SYSTEM),
        ("sol_dest", sol_wd.dest_key, FOREIGN_PROG),
        ("sol_payout", sol_wd.payout_key, FOREIGN_PROG),
    ] {
        let mut w = sol_wd.world.clone();
        let mut acc = w.get_account(&addr(key)).unwrap();
        acc.owner = addr(bad_owner);
        w.set_account(addr(key), acc).map_err(|e| anyhow!("{e:?}"))?;
        rec.record_neg(
            cat,
            &format!("{lbl}_wrong_owner"),
            &mut w,
            &[sol_wd.carrier_ix.clone(), sol_wd.pool_ix.clone()],
            &[payer],
            &sol_wd.protected,
            &format!("SOL ASQ2 account {lbl} owner changed to {bad_owner}"),
        )?;
    }
    // SPL AS2D wrong owners (source, vault, mint, lane, page)
    for (lbl, key, bad_owner) in [
        ("source", spl_life.src_token_key, FOREIGN_PROG),
        ("vault", spl_life.vault_key, FOREIGN_PROG),
        ("mint", MINT, SYSTEM),
        ("lane", spl_life.lanes[0], FOREIGN_PROG),
    ] {
        let mut w = spl_life.after_ckpt_world.clone();
        let mut acc = w.get_account(&addr(key)).unwrap();
        acc.owner = addr(bad_owner);
        w.set_account(addr(key), acc).map_err(|e| anyhow!("{e:?}"))?;
        rec.record_neg(
            cat,
            &format!("spl_as2d_wrong_owner_{lbl}"),
            &mut w,
            &[spl_life.deposit_ix.clone()],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &format!("SPL AS2D account {lbl} owner changed to {bad_owner}"),
        )?;
    }

    // 5c. Missing required signers (separate fee_payer signs the tx so the program actually executes!)
    // ASQ2 payer unsigned
    {
        let mut ix = spl_wd.pool_ix.clone();
        ix.accounts[5].is_signer = false; // payer at slot 5
        let mut cix = spl_wd.carrier_ix.clone();
        cix.accounts[0] = meta(kp_pk(fee_payer), true, false);
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            "spl_asq2_payer_not_signer",
            &mut w,
            &[cix, ix],
            &[fee_payer],
            &spl_wd.protected,
            "SPL ASQ2 payer passed with is_signer=false",
        )?;
    }
    // SPL AS2D source authority unsigned
    {
        let mut ix = spl_life.deposit_ix.clone();
        ix.accounts[5].is_signer = false; // dep_auth at slot 5
        let mut w = spl_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            "spl_as2d_dep_auth_not_signer",
            &mut w,
            &[ix],
            &[fee_payer],
            &spl_life.protected_all,
            "SPL AS2D source authority passed with is_signer=false",
        )?;
    }
    // SOL AS2D payer unsigned
    {
        let mut ix = sol_life.deposit_ix.clone();
        ix.accounts[3].is_signer = false;
        let mut w = sol_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            "sol_as2d_payer_not_signer",
            &mut w,
            &[ix],
            &[fee_payer],
            &sol_life.protected_all,
            "SOL AS2D payer passed with is_signer=false",
        )?;
    }
    // AS2I payer unsigned
    {
        let mut ix = spl_life.init_ix.clone();
        let payer_idx = ix.accounts.len() - 2;
        ix.accounts[payer_idx].is_signer = false;
        let mut w = spl_life.init_world_empty.clone();
        rec.record_neg(
            cat,
            "spl_as2i_payer_not_signer",
            &mut w,
            &[ix],
            &[fee_payer],
            &spl_life.protected_all,
            "SPL AS2I payer passed with is_signer=false",
        )?;
    }
    // AS2C payer unsigned
    {
        let mut ix = sol_life.ckpt_ix.clone();
        let payer_idx = ix.accounts.len() - 2;
        ix.accounts[payer_idx].is_signer = false;
        let mut w = sol_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            "sol_as2c_payer_not_signer",
            &mut w,
            &[ix],
            &[fee_payer],
            &sol_life.protected_all,
            "SOL AS2C payer passed with is_signer=false",
        )?;
    }

    // 5d. Unexpected extra signer flags on keypair-backed non-signer accounts (signed validly so sigverify passes!)
    // SPL ASQ2 dest (slot 13) and payout (slot 16) signed
    for (lbl, slot, extra_kp) in [
        ("spl_asq2_dest_unexpected_signer", 13usize, dest_kp),
        ("spl_asq2_payout_unexpected_signer", 16usize, payout_kp),
    ] {
        let mut ix = spl_wd.pool_ix.clone();
        ix.accounts[slot].is_signer = true;
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            lbl,
            &mut w,
            &[spl_wd.carrier_ix.clone(), ix],
            &[payer, extra_kp],
            &spl_wd.protected,
            &format!("{lbl} with real signature on slot {slot}"),
        )?;
    }
    // SPL AS2D source token account unexpectedly signed
    {
        let mut ix = spl_life.deposit_ix.clone();
        ix.accounts[4].is_signer = true;
        let mut w = spl_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            "spl_as2d_source_unexpected_signer",
            &mut w,
            &[ix],
            &[payer, dep_auth, src_kp],
            &spl_life.protected_all,
            "SPL AS2D source token account signed with real signature",
        )?;
    }
    // Proof account backed by a keypair and passed with is_signer=true (both Pool ASQ2 and Direct Verifier)
    {
        let proof_kp = Keypair::new_from_array([0x77; 32]);
        let pk = kp_pk(&proof_kp);
        let mut w = spl_wd.world.clone();
        put(&mut w, pk, UPLOAD_PROG, 500_000_000, spl_wd.staged_bytes.clone())?;
        let mut ix = spl_wd.pool_ix.clone();
        ix.accounts[10] = meta(pk, true, false);
        rec.record_neg(
            cat,
            "spl_asq2_proof_unexpected_signer",
            &mut w,
            &[spl_wd.carrier_ix.clone(), ix],
            &[payer, &proof_kp],
            &spl_wd.protected,
            "SPL ASQ2 keypair-backed proof account marked is_signer=true",
        )?;
        let mut wv = spl_wd.world.clone();
        put(&mut wv, pk, UPLOAD_PROG, 500_000_000, spl_wd.staged_bytes.clone())?;
        let mut vix = spl_wd.direct_verifier_ix.clone();
        vix.accounts[0] = meta(pk, true, false);
        rec.record_neg(
            cat,
            "verifier_asq2_proof_unexpected_signer",
            &mut wv,
            &[vix],
            &[payer, &proof_kp],
            &spl_wd.protected,
            "Direct verifier proof account marked is_signer=true",
        )?;
    }

    // 5e. Flip `is_writable` on EVERY account slot of SPL ASQ2 (19), SOL ASQ2 (16), and Direct Verifier (7)!
    // Note: Solana's Agave message sanitizer silently demotes `is_writable = true` to `false` for reserved
    // non-writable builtin/sysvar keys (`system_program::ID` and `sysvar::instructions::ID`) before invoking
    // the program. For those two reserved keys we verify that the transaction settles the exact valid payment
    // and leaves the reserved accounts unchanged; every other slot MUST reject with zero state change.
    let sys_addr = addr(SYSTEM);
    let ix_sysvar_addr = addr(solana_program::sysvar::instructions::ID);
    for (prefix, fix) in [("spl_asq2", spl_wd), ("sol_asq2", sol_wd)] {
        for i in 0..fix.pool_ix.accounts.len() {
            let mut ix = fix.pool_ix.clone();
            let orig_w = ix.accounts[i].is_writable;
            ix.accounts[i].is_writable = !orig_w;
            let mut w = fix.world.clone();
            let signers: Vec<&Keypair> = if i == 5 { vec![fee_payer, payer] } else { vec![payer] };
            let is_reserved_demoted =
                !orig_w && (ix.accounts[i].pubkey == sys_addr || ix.accounts[i].pubkey == ix_sysvar_addr);
            if is_reserved_demoted {
                w.expire_blockhash();
                match send_signed_tx(&mut w, &[fix.carrier_ix.clone(), ix], &signers, STRICT_LIMIT) {
                    Ok((cu, _, ret)) => {
                        if ret.len() != 888 {
                            rec.record_anomaly(cat, &format!("{prefix}_reserved_demoted_slot{i}"), "unexpected_ret_len", &format!("len={}", ret.len()));
                        } else {
                            rec.record_pos(
                                cat,
                                &format!("{prefix}_reserved_key_demoted_slot{i}"),
                                "aspis_pool+verifier",
                                "ASQ2",
                                cu,
                                json!({"note": "Solana runtime demotes writable flag on reserved key before program execution"}),
                            );
                        }
                    }
                    Err(e) => rec.record_anomaly(cat, &format!("{prefix}_reserved_demoted_slot{i}"), "reserved_key_unexpected_err", &e),
                }
            } else {
                rec.record_neg(
                    cat,
                    &format!("{prefix}_flip_writable_slot{i}_to_{}", !orig_w),
                    &mut w,
                    &[fix.carrier_ix.clone(), ix],
                    &signers,
                    &fix.protected,
                    &format!("{prefix} slot {i} is_writable flipped to {}", !orig_w),
                )?;
            }
        }
    }
    for i in 0..spl_wd.direct_verifier_ix.accounts.len() {
        let mut ix = spl_wd.direct_verifier_ix.clone();
        ix.accounts[i].is_writable = true; // all 7 must be readonly
        let mut w = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("verifier_asq2_writable_slot{i}"),
            &mut w,
            &[ix],
            &[payer],
            &spl_wd.protected,
            &format!("Direct verifier slot {i} marked writable"),
        )?;
    }
    Ok(())
}

/// Family 6: Exhaustive pairwise duplicated accounts `(i, j)` + missing/extra accounts.
fn run_duplicated_accounts(
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    sol_wd: &PaymentFixture,
    spl_life: &LifecycleOutputs,
    sol_life: &LifecycleOutputs,
    payer: &Keypair,
    dep_auth: &Keypair,
) -> Result<()> {
    let cat = "duplicated_accounts";

    // Helper: alias accounts[j] = accounts[i] (keeping signer false unless already signed by tx)
    let make_alias = |orig: &Instruction, i: usize, j: usize| -> Instruction {
        let mut ix = orig.clone();
        let target_pk = ix.accounts[i].pubkey;
        ix.accounts[j].pubkey = target_pk;
        ix.accounts[j].is_signer = ix.accounts[i].is_signer;
        ix
    };

    // 6a. SPL ASQ2: ALL C(19, 2) = 171 pairs!
    let n_spl = spl_wd.pool_ix.accounts.len();
    for i in 0..n_spl {
        for j in (i + 1)..n_spl {
            let ix = make_alias(&spl_wd.pool_ix, i, j);
            let mut w = spl_wd.world.clone();
            rec.record_neg(
                cat,
                &format!("spl_asq2_dup_{i}_{j}"),
                &mut w,
                &[spl_wd.carrier_ix.clone(), ix],
                &[payer],
                &spl_wd.protected,
                &format!("SPL ASQ2 duplicated account slot {j} = slot {i}"),
            )?;
        }
    }

    // 6b. SOL ASQ2: ALL C(16, 2) = 120 pairs!
    let n_sol = sol_wd.pool_ix.accounts.len();
    for i in 0..n_sol {
        for j in (i + 1)..n_sol {
            let ix = make_alias(&sol_wd.pool_ix, i, j);
            let mut w = sol_wd.world.clone();
            rec.record_neg(
                cat,
                &format!("sol_asq2_dup_{i}_{j}"),
                &mut w,
                &[sol_wd.carrier_ix.clone(), ix],
                &[payer],
                &sol_wd.protected,
                &format!("SOL ASQ2 duplicated account slot {j} = slot {i}"),
            )?;
        }
    }

    // 6c. Direct Verifier ASQ2: ALL C(7, 2) = 21 pairs!
    for i in 0..7usize {
        for j in (i + 1)..7usize {
            let ix = make_alias(&spl_wd.direct_verifier_ix, i, j);
            let mut w = spl_wd.world.clone();
            rec.record_neg(
                cat,
                &format!("verifier_asq2_dup_{i}_{j}"),
                &mut w,
                &[ix],
                &[payer],
                &spl_wd.protected,
                &format!("Direct Verifier ASQ2 duplicated account slot {j} = slot {i}"),
            )?;
        }
    }

    // 6d. SPL AS2D (8 accounts): ALL C(8, 2) = 28 pairs!
    let n_dep = spl_life.deposit_ix.accounts.len();
    for i in 0..n_dep {
        for j in (i + 1)..n_dep {
            let ix = make_alias(&spl_life.deposit_ix, i, j);
            let mut w = spl_life.after_ckpt_world.clone();
            rec.record_neg(
                cat,
                &format!("spl_as2d_dup_{i}_{j}"),
                &mut w,
                &[ix],
                &[payer, dep_auth],
                &spl_life.protected_all,
                &format!("SPL AS2D duplicated account slot {j} = slot {i}"),
            )?;
        }
    }

    // 6e. AS2C (12 accounts): ALL C(12, 2) = 66 pairs!
    let n_ckpt = sol_life.ckpt_ix.accounts.len();
    for i in 0..n_ckpt {
        for j in (i + 1)..n_ckpt {
            let ix = make_alias(&sol_life.ckpt_ix, i, j);
            let mut w = sol_life.after_ckpt_world.clone();
            rec.record_neg(
                cat,
                &format!("sol_as2c_dup_{i}_{j}"),
                &mut w,
                &[ix],
                &[payer],
                &sol_life.protected_all,
                &format!("SOL AS2C duplicated account slot {j} = slot {i}"),
            )?;
        }
    }

    // 6f. AS2I key duplicate pairs + missing/extra accounts on all instructions.
    for (lbl, i, j) in [
        ("master_lane0", 0usize, 1usize),
        ("lane0_lane1", 1, 2),
        ("lane7_mint", 8, 9),
        ("mint_vault", 9, 10),
        ("vault_payer", 10, 12),
    ] {
        let ix = make_alias(&spl_life.init_ix, i, j);
        let mut w = spl_life.init_world_empty.clone();
        rec.record_neg(
            cat,
            &format!("spl_as2i_dup_{lbl}"),
            &mut w,
            &[ix],
            &[payer],
            &spl_life.protected_all,
            &format!("SPL AS2I duplicated accounts {lbl}"),
        )?;
    }

    // Missing last account & extra trailing account
    let extra_meta = meta(FOREIGN_PROG, false, false);
    for (lbl, base_ix, base_w, carrier, signers, prot) in [
        ("spl_asq2", &spl_wd.pool_ix, &spl_wd.world, Some(&spl_wd.carrier_ix), vec![payer], &spl_wd.protected),
        ("sol_asq2", &sol_wd.pool_ix, &sol_wd.world, Some(&sol_wd.carrier_ix), vec![payer], &sol_wd.protected),
        ("verifier_asq2", &spl_wd.direct_verifier_ix, &spl_wd.world, None, vec![payer], &spl_wd.protected),
        ("spl_as2d", &spl_life.deposit_ix, &spl_life.after_ckpt_world, None, vec![payer, dep_auth], &spl_life.protected_all),
        ("sol_as2c", &sol_life.ckpt_ix, &sol_life.after_ckpt_world, None, vec![payer], &sol_life.protected_all),
        ("spl_as2i", &spl_life.init_ix, &spl_life.init_world_empty, None, vec![payer], &spl_life.protected_all),
    ] {
        // Truncate 1 account
        let mut ix_short = base_ix.clone();
        ix_short.accounts.pop();
        let mut w1 = base_w.clone();
        let ixs1 = match carrier {
            Some(c) => vec![c.clone(), ix_short],
            None => vec![ix_short],
        };
        rec.record_neg(
            cat,
            &format!("{lbl}_missing_account"),
            &mut w1,
            &ixs1,
            &signers,
            prot,
            &format!("{lbl} missing last account"),
        )?;
        // Extra account
        let mut ix_long = base_ix.clone();
        ix_long.accounts.push(extra_meta.clone());
        let mut w2 = base_w.clone();
        let ixs2 = match carrier {
            Some(c) => vec![c.clone(), ix_long],
            None => vec![ix_long],
        };
        rec.record_neg(
            cat,
            &format!("{lbl}_extra_account"),
            &mut w2,
            &ixs2,
            &signers,
            prot,
            &format!("{lbl} extra trailing account"),
        )?;
    }
    Ok(())
}

/// Family 7: Nullifier used twice (replays, second distinct tx with same nullifier, pre-occupied marker).
fn run_nullifier_reuse(
    rec: &mut Recorder,
    spl_life: &LifecycleOutputs,
    sol_life: &LifecycleOutputs,
    spl_wd: &PaymentFixture,
    payer: &Keypair,
) -> Result<()> {
    let cat = "nullifier_reuse";
    let verifier_cpi = format!("{} invoke [2]", VERIFIER);

    // 7a. Replay every one of the 8 settled payments on its post-spend world.
    for (case_name, world, carrier_ix, pool_ix, prot, _marker_key) in
        spl_life.post_spend_worlds.iter().chain(sol_life.post_spend_worlds.iter())
    {
        let mut w = world.clone();
        let err = rec.record_neg(
            cat,
            &format!("replay_{case_name}"),
            &mut w,
            &[carrier_ix.clone(), pool_ix.clone()],
            &[payer],
            prot,
            &format!("replay settled payment {case_name} with fresh blockhash"),
        )?;
        if err.contains(&verifier_cpi) {
            rec.record_anomaly(
                cat,
                &format!("replay_{case_name}"),
                "replay_reached_verifier_cpi",
                &err,
            );
        }
    }

    // 7b. Distinct second payment attempt reusing an already-consumed nullifier (e.g. different expiry / amount)
    {
        let (case_name, world, carrier_ix, pool_ix, prot, _) = &spl_life.post_spend_worlds[3];
        let mut ix = pool_ix.clone();
        // Change expiry slot (+1) to make it a distinct transaction body with the same nullifier
        let exp = u32::from_le_bytes(ix.data[113 + 312..113 + 316].try_into().unwrap()) + 1;
        ix.data[113 + 312..113 + 316].copy_from_slice(&exp.to_le_bytes());
        let mut w = world.clone();
        let err = rec.record_neg(
            cat,
            &format!("second_tx_same_nullifier_{case_name}"),
            &mut w,
            &[carrier_ix.clone(), ix],
            &[payer],
            prot,
            "second distinct tx reusing already-consumed nullifier",
        )?;
        if err.contains(&verifier_cpi) {
            rec.record_anomaly(cat, "second_tx_same_nullifier", "reached_verifier_cpi", &err);
        }
    }

    // 7c. Pre-occupied / corrupted nullifier marker PDA before first spend
    let marker_variants: Vec<(&str, Pubkey, Vec<u8>)> = vec![
        ("pre_populated_valid_len_byte0", POOL, { let mut d = vec![0u8; NULLIFIER_MARKER_24_BYTES]; d[0] = 1; d }),
        ("pre_populated_valid_len_last", POOL, { let mut d = vec![0u8; NULLIFIER_MARKER_24_BYTES]; d[NULLIFIER_MARKER_24_BYTES - 1] = 1; d }),
        ("pool_owned_len_0", POOL, vec![]),
        ("pool_owned_len_47", POOL, vec![0u8; NULLIFIER_MARKER_24_BYTES - 1]),
        ("pool_owned_len_49", POOL, vec![0u8; NULLIFIER_MARKER_24_BYTES + 1]),
        ("foreign_owned_nonempty", FOREIGN_PROG, vec![0xaa; NULLIFIER_MARKER_24_BYTES]),
        ("verifier_owned_zero", VERIFIER, vec![0u8; NULLIFIER_MARKER_24_BYTES]),
    ];
    for (lbl, owner, data) in marker_variants {
        let mut w = spl_wd.world.clone();
        put(&mut w, spl_wd.marker_key, owner, 10_000_000, data)?;
        rec.record_neg(
            cat,
            &format!("marker_{lbl}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("pre-existing nullifier marker ({lbl})"),
        )?;
    }
    Ok(())
}

/// Family 8: Expired payments, boundary slots, and post-proving expiry tampering.
fn run_expired_payments(
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    sol_wd: &PaymentFixture,
    payer: &Keypair,
) -> Result<()> {
    let cat = "expired_payments";
    let verifier_cpi = format!("{} invoke [2]", VERIFIER);

    for (prefix, fix) in [("spl_wd", spl_wd), ("sol_wd", sol_wd)] {
        let exp = u64::from(fix.expiry_slot); // 300

        // 8a. Valid boundary acceptances: clock == expiry - 1 and clock == expiry
        for (blbl, slot) in [("clock_eq_expiry_minus_1", exp - 1), ("clock_eq_expiry", exp)] {
            let mut w = fix.world.clone();
            w.warp_to_slot(slot);
            w.expire_blockhash();
            match send_signed_tx(
                &mut w,
                &[fix.carrier_ix.clone(), fix.pool_ix.clone()],
                &[payer],
                STRICT_LIMIT,
            ) {
                Ok((cu, _, _)) => rec.record_pos(
                    cat,
                    &format!("{prefix}_{blbl}"),
                    "aspis_pool+verifier",
                    "ASQ2",
                    cu,
                    json!({"clock": slot, "expiry_slot": exp}),
                ),
                Err(e) => rec.record_anomaly(
                    cat,
                    &format!("{prefix}_{blbl}"),
                    "valid_expiry_boundary_rejected",
                    &e,
                ),
            }
        }

        // 8b. Expired clocks: expiry+1, expiry+100, u32::MAX, u32::MAX+1, u64::MAX
        for (elbl, slot) in [
            ("expiry_plus_1", exp + 1),
            ("expiry_plus_100", exp + 100),
            ("u32_max", u64::from(u32::MAX)),
            ("past_u32_range", 1u64 << 32),
            ("u64_max", u64::MAX),
        ] {
            let mut w = fix.world.clone();
            w.warp_to_slot(slot);
            let err = rec.record_neg(
                cat,
                &format!("{prefix}_expired_{elbl}"),
                &mut w,
                &[fix.carrier_ix.clone(), fix.pool_ix.clone()],
                &[payer],
                &fix.protected,
                &format!("{prefix} clock={slot} > expiry={exp}"),
            )?;
            if !err.contains(EXPIRED_CODE_STR) || err.contains(&verifier_cpi) {
                rec.record_anomaly(
                    cat,
                    &format!("{prefix}_expired_{elbl}"),
                    "wrong_expiry_rejection_layer",
                    &err,
                );
            }
        }

        // 8c. Post-proving expiry edits and byte flips
        let off = 113 + 312;
        for (tlbl, new_exp) in [
            ("zero", 0u32),
            ("one", 1u32),
            ("below_clock_149", 149u32),
            ("at_clock_150", 150u32),
            ("expiry_minus_1", fix.expiry_slot - 1),
            ("expiry_plus_1", fix.expiry_slot + 1),
            ("u32_max", u32::MAX),
        ] {
            let mut ix = fix.pool_ix.clone();
            ix.data[off..off + 4].copy_from_slice(&new_exp.to_le_bytes());
            let mut w = fix.world.clone();
            let err = rec.record_neg(
                cat,
                &format!("{prefix}_tamper_expiry_{tlbl}"),
                &mut w,
                &[fix.carrier_ix.clone(), ix],
                &[payer],
                &fix.protected,
                &format!("{prefix} post-proving expiry edited to {new_exp} at clock 150"),
            )?;
            let expect_pool_expired = new_exp < 150;
            if expect_pool_expired && (!err.contains(EXPIRED_CODE_STR) || err.contains(&verifier_cpi)) {
                rec.record_anomaly(cat, &format!("{prefix}_tamper_expiry_{tlbl}"), "expected_pool_expired", &err);
            }
            if !expect_pool_expired && (!err.contains(&verifier_cpi) || err.contains(EXPIRED_CODE_STR)) {
                rec.record_anomaly(cat, &format!("{prefix}_tamper_expiry_{tlbl}"), "expected_verifier_rejection", &err);
            }
        }
        // Single-bit flips on each of the 4 expiry bytes via Direct Verifier ASQ2
        for b in 0..4usize {
            for mask in [0x01u8, 0x80] {
                let mut vix = fix.direct_verifier_ix.clone();
                vix.data[off + b] ^= mask;
                let mut w = fix.world.clone();
                rec.record_neg(
                    cat,
                    &format!("{prefix}_verifier_expiry_b{b}_xor{mask:02x}"),
                    &mut w,
                    &[vix],
                    &[payer],
                    &fix.protected,
                    &format!("{prefix} direct verifier expiry byte {b} xor 0x{mask:02x}"),
                )?;
            }
        }
    }
    Ok(())
}

/// Family 9: SPL mint and decimals mismatches, Token-2022 / malformed mints & token accounts,
/// valid multi-decimal pools, and SOL/SPL cross-confusion.
fn run_spl_mint_and_decimals(
    elfs: &Elfs,
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    sol_wd: &PaymentFixture,
    spl_life: &LifecycleOutputs,
    sol_life: &LifecycleOutputs,
    payer: &Keypair,
    dep_auth: &Keypair,
) -> Result<()> {
    let cat = "spl_mint_and_decimals";
    let payer_pk = kp_pk(payer);
    let dep_auth_pk = kp_pk(dep_auth);

    // 9a. Valid pools across valid decimals 0, 1, 3, 9, 12, 13 (AS2I + AS2D verifying exact unit scaling!)
    for (idx, dec) in [(0u8, 0u8), (1, 1), (2, 3), (3, 9), (4, 12), (5, 13)] {
        let mut mint_bytes = [0x60u8; 32];
        mint_bytes[0] = 0x60 + idx;
        let test_mint = Pubkey::new_from_array(mint_bytes);
        let test_src = Pubkey::new_from_array([0x68 + idx; 32]);
        let (m_key, _) = pool_v1_pair_forest_master_address(&POOL, &test_mint);
        let m_lanes: [Pubkey; 8] = core::array::from_fn(|i| {
            pool_v1_pair_forest_lane_address(&POOL, &m_key, i as u8).unwrap().0
        });
        let (v_key, _) = pool_v1_vault_token_account_address(&POOL, &m_key);
        let unit: u64 = if dec <= 3 { 1 } else { 10u64.pow(u32::from(dec - 3)) };

        let mut w = new_base_svm(elfs, 150, STRICT_LIMIT)?;
        put(&mut w, payer_pk, SYSTEM, 500_000_000_000, vec![])?;
        put(&mut w, dep_auth_pk, SYSTEM, 10_000_000, vec![])?;
        put(&mut w, test_mint, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(dec))?;
        put(
            &mut w,
            test_src,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(test_mint, dep_auth_pk, 1_000u64.checked_mul(unit).unwrap()),
        )?;

        let init = PoolInitializationV1 {
            asset_mint: test_mint.to_bytes(),
            token_program: LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
            deployment_domain: DOMAIN,
            asset_id: M31(100 + u32::from(dec)),
            verifier_policy: VerifierPolicyV1 {
                registry_program: REGISTRY.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: POLICY,
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                    | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
            },
        };
        let mut init_accs = vec![meta(m_key, false, true)];
        for l in m_lanes {
            init_accs.push(meta(l, false, true));
        }
        init_accs.push(meta(test_mint, false, false));
        init_accs.push(meta(v_key, false, true));
        init_accs.push(meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
        init_accs.push(meta(payer_pk, true, true));
        init_accs.push(meta(SYSTEM, false, false));
        let iix = Instruction {
            program_id: addr(POOL),
            accounts: init_accs,
            data: encode_pair_forest_initialize_w24_instruction(&init)
                .map_err(|e| anyhow!("{e:?}"))?
                .to_vec(),
        };
        let (icu, _, _) = send_signed_tx(&mut w, &[iix], &[payer], STRICT_LIMIT)
            .map_err(|e| anyhow!("dec={dec} AS2I: {e}"))?;
        rec.record_pos(
            cat,
            &format!("valid_spl_dec{dec}_AS2I"),
            "aspis_pool",
            "AS2I",
            icu,
            json!({"decimals": dec, "unit": unit}),
        );

        let owner = derive_owner_key_24(&[M31(1 + u32::from(idx)); 10]);
        let page0 = pool_v1_root_page_address(&POOL, &m_lanes[0], 0).0;
        let dix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(m_key, false, false),
                meta(m_lanes[0], false, true),
                meta(page0, false, true),
                meta(test_mint, false, false),
                meta(test_src, false, true),
                meta(dep_auth_pk, true, false),
                meta(v_key, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&owner, 7, 0, 0)?.to_vec(),
        };
        w.expire_blockhash();
        let (dcu, _, _) = send_signed_tx(&mut w, &[dix], &[payer, dep_auth], STRICT_LIMIT)
            .map_err(|e| anyhow!("dec={dec} AS2D: {e}"))?;
        ensure!(token_balance(&w, v_key, false) == 7 * unit, "dec={dec} unit scaling mismatch");
        rec.record_pos(
            cat,
            &format!("valid_spl_dec{dec}_AS2D"),
            "aspis_pool",
            "AS2D",
            dcu,
            json!({"decimals": dec, "unit": unit, "vault_base_units": 7 * unit}),
        );
    }

    // 9b. Out-of-range / overflowing decimals on AS2I (14, 15, 18 overflow VALUE_LIMIT-1; 19, 20, 128, 255 unsupported)
    for bad_dec in [14u8, 15, 18, 19, 20, 128, 255] {
        let mut w = spl_life.init_world_empty.clone();
        put(&mut w, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(bad_dec))?;
        rec.record_neg(
            cat,
            &format!("as2i_mint_decimals_{bad_dec}"),
            &mut w,
            &[spl_life.init_ix.clone()],
            &[payer],
            &spl_life.protected_all,
            &format!("AS2I with mint decimals={bad_dec}"),
        )?;
    }

    // 9c. Out-of-range / mismatched decimals on AS2D and ASQ2
    for bad_dec in [19u8, 20, 255] {
        let mut wd = spl_life.after_ckpt_world.clone();
        put(&mut wd, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(bad_dec))?;
        rec.record_neg(
            cat,
            &format!("as2d_mint_decimals_{bad_dec}"),
            &mut wd,
            &[spl_life.deposit_ix.clone()],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &format!("AS2D with mint decimals={bad_dec}"),
        )?;
        let mut wq = spl_wd.world.clone();
        put(&mut wq, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(bad_dec))?;
        rec.record_neg(
            cat,
            &format!("asq2_mint_decimals_{bad_dec}"),
            &mut wq,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("ASQ2 with mint decimals={bad_dec}"),
        )?;
    }
    // High decimals causing overflow in AS2D (dec=18, amount=20_000 -> 2e19 > u64::MAX) and insufficient funds in ASQ2 (dec=9 on 6-dec vault)
    {
        let mut wd = spl_life.after_ckpt_world.clone();
        put(&mut wd, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(18))?;
        let mut ix = spl_life.deposit_ix.clone();
        ix.data[48..52].copy_from_slice(&20_000u32.to_le_bytes());
        rec.record_neg(
            cat,
            "as2d_mint_decimals_18_overflow",
            &mut wd,
            &[ix],
            &[payer, dep_auth],
            &spl_life.protected_all,
            "AS2D amount=20000 at decimals=18 overflows u64",
        )?;
        let mut wq = spl_wd.world.clone();
        put(&mut wq, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(9))?;
        rec.record_neg(
            cat,
            "asq2_mint_decimals_9_insufficient_vault",
            &mut wq,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            "ASQ2 with mint decimals=9 on 6-decimal-funded vault",
        )?;
    }

    // 9d. Wrong mint account passed in AS2I, AS2D, ASQ2 (MINT_B same decimals 6; MINT_C different decimals 9)
    for (mlbl, bad_mint) in [("mintB_dec6", MINT_B), ("mintC_dec9", MINT_C)] {
        // AS2I mint slot = 9
        let mut iix = spl_life.init_ix.clone();
        iix.accounts[9].pubkey = addr(bad_mint);
        let mut wi = spl_life.init_world_empty.clone();
        rec.record_neg(
            cat,
            &format!("as2i_wrong_mint_{mlbl}"),
            &mut wi,
            &[iix],
            &[payer],
            &spl_life.protected_all,
            &format!("AS2I wrong mint account {mlbl}"),
        )?;
        // AS2D mint slot = 3
        let mut dix = spl_life.deposit_ix.clone();
        dix.accounts[3].pubkey = addr(bad_mint);
        let mut wd = spl_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            &format!("as2d_wrong_mint_{mlbl}"),
            &mut wd,
            &[dix],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &format!("AS2D wrong mint account {mlbl}"),
        )?;
        // ASQ2 mint slot = 11
        let mut qix = spl_wd.pool_ix.clone();
        qix.accounts[11].pubkey = addr(bad_mint);
        let mut wq = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("asq2_wrong_mint_{mlbl}"),
            &mut wq,
            &[spl_wd.carrier_ix.clone(), qix],
            &[payer],
            &spl_wd.protected,
            &format!("ASQ2 wrong mint account {mlbl}"),
        )?;
    }

    // 9e. Token accounts whose embedded mint field (bytes 0..32) does not match pool mint
    for (lbl, key, is_dep) in [
        ("as2d_source_wrong_mint", spl_life.src_token_key, true),
        ("as2d_vault_wrong_mint", spl_life.vault_key, true),
        ("asq2_vault_wrong_mint", spl_wd.vault_key, false),
        ("asq2_dest_wrong_mint", spl_wd.dest_key, false),
        ("asq2_payout_wrong_mint", spl_wd.payout_key, false),
    ] {
        if is_dep {
            let mut w = spl_life.after_ckpt_world.clone();
            let mut acc = w.get_account(&addr(key)).unwrap();
            acc.data[..32].copy_from_slice(MINT_C.as_ref());
            w.set_account(addr(key), acc).map_err(|e| anyhow!("{e:?}"))?;
            rec.record_neg(
                cat,
                lbl,
                &mut w,
                &[spl_life.deposit_ix.clone()],
                &[payer, dep_auth],
                &spl_life.protected_all,
                &format!("{lbl}: token account embedded mint set to MINT_C (dec 9)"),
            )?;
        } else {
            let mut w = spl_wd.world.clone();
            let mut acc = w.get_account(&addr(key)).unwrap();
            acc.data[..32].copy_from_slice(MINT_C.as_ref());
            w.set_account(addr(key), acc).map_err(|e| anyhow!("{e:?}"))?;
            rec.record_neg(
                cat,
                lbl,
                &mut w,
                &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
                &[payer],
                &spl_wd.protected,
                &format!("{lbl}: token account embedded mint set to MINT_C (dec 9)"),
            )?;
        }
    }

    // 9f. Malformed mints (uninitialized, wrong lengths / Token-2022 extensions, bad COption) & malformed token accounts
    let bad_mints: Vec<(&str, Pubkey, Vec<u8>)> = vec![
        ("uninitialized", LEGACY_SPL_TOKEN_PROGRAM_ID, { let mut d = mint_data(6); d[45] = 0; d }),
        ("init_flag_2", LEGACY_SPL_TOKEN_PROGRAM_ID, { let mut d = mint_data(6); d[45] = 2; d }),
        ("len_0", LEGACY_SPL_TOKEN_PROGRAM_ID, vec![]),
        ("len_81", LEGACY_SPL_TOKEN_PROGRAM_ID, mint_data(6)[..81].to_vec()),
        ("len_83_ext", LEGACY_SPL_TOKEN_PROGRAM_ID, [mint_data(6).as_slice(), &[0u8]].concat()),
        ("len_165_tok2022", LEGACY_SPL_TOKEN_PROGRAM_ID, [mint_data(6).as_slice(), &[0u8; 83]].concat()),
        ("owner_tok2022", TOKEN_2022_PROG, mint_data(6)),
        ("bad_coption_auth", LEGACY_SPL_TOKEN_PROGRAM_ID, { let mut d = mint_data(6); d[0] = 2; d }),
        ("bad_coption_none_nonzero", LEGACY_SPL_TOKEN_PROGRAM_ID, { let mut d = mint_data(6); d[4] = 1; d }),
        ("bad_coption_freeze", LEGACY_SPL_TOKEN_PROGRAM_ID, { let mut d = mint_data(6); d[46] = 2; d }),
    ];
    for (mlbl, owner, data) in bad_mints {
        let mut w = spl_wd.world.clone();
        put(&mut w, MINT, owner, 10_000_000, data)?;
        rec.record_neg(
            cat,
            &format!("asq2_bad_mint_{mlbl}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("ASQ2 malformed mint ({mlbl})"),
        )?;
    }

    // Malformed token accounts (vault/dest: Token-2022 len, frozen, uninitialized, wrapped SOL, delegate, close_auth)
    let mut bad_tok_cases: Vec<(&str, Pubkey, Box<dyn Fn(&mut Vec<u8>)>)> = vec![
        ("vault_len_166", spl_wd.vault_key, Box::new(|d| d.push(0))),
        ("vault_frozen", spl_wd.vault_key, Box::new(|d| d[108] = 2)),
        ("vault_uninit", spl_wd.vault_key, Box::new(|d| d[108] = 0)),
        ("vault_is_native", spl_wd.vault_key, Box::new(|d| { d[109] = 1; d[113..121].copy_from_slice(&1u64.to_le_bytes()); })),
        ("vault_has_delegate", spl_wd.vault_key, Box::new(|d| { d[72] = 1; d[76] = 0x55; })),
        ("vault_has_close_auth", spl_wd.vault_key, Box::new(|d| { d[129] = 1; d[133] = 0x55; })),
        ("dest_len_164", spl_wd.dest_key, Box::new(|d| { d.pop(); })),
        ("dest_is_native", spl_wd.dest_key, Box::new(|d| { d[109] = 1; d[113..121].copy_from_slice(&1u64.to_le_bytes()); })),
        ("dest_frozen", spl_wd.dest_key, Box::new(|d| d[108] = 2)),
    ];
    for (tlbl, key, mutator) in bad_tok_cases.drain(..) {
        let mut w = spl_wd.world.clone();
        let mut acc = w.get_account(&addr(key)).unwrap();
        mutator(&mut acc.data);
        w.set_account(addr(key), acc).map_err(|e| anyhow!("{e:?}"))?;
        rec.record_neg(
            cat,
            &format!("asq2_bad_token_acct_{tlbl}"),
            &mut w,
            &[spl_wd.carrier_ix.clone(), spl_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            &format!("ASQ2 malformed token account ({tlbl})"),
        )?;
    }

    // Wrong token program passed (Token-2022, SYSTEM, spl_noop) on AS2D and ASQ2
    for (plbl, bad_tp) in [
        ("token2022", TOKEN_2022_PROG),
        ("system", SYSTEM),
        ("noop", Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
    ] {
        let mut qix = spl_wd.pool_ix.clone();
        qix.accounts[15].pubkey = addr(bad_tp);
        let mut wq = spl_wd.world.clone();
        rec.record_neg(
            cat,
            &format!("asq2_wrong_token_prog_{plbl}"),
            &mut wq,
            &[spl_wd.carrier_ix.clone(), qix],
            &[payer],
            &spl_wd.protected,
            &format!("ASQ2 token program replaced with {plbl}"),
        )?;
        let mut dix = spl_life.deposit_ix.clone();
        dix.accounts[7].pubkey = addr(bad_tp);
        let mut wd = spl_life.after_ckpt_world.clone();
        rec.record_neg(
            cat,
            &format!("as2d_wrong_token_prog_{plbl}"),
            &mut wd,
            &[dix],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &format!("AS2D token program replaced with {plbl}"),
        )?;
    }

    // 9g. Native-SOL vs SPL cross-confusion on AS2I (INITIALIZE_MINT_OFFSET = 8..40)
    {
        // NATIVE_SOL_ASSET_MINT paired with SPL initialize account list
        let mut ix = spl_life.init_ix.clone();
        ix.data[8..40].copy_from_slice(NATIVE_SOL_ASSET_MINT.as_ref());
        let mut w = spl_life.init_world_empty.clone();
        rec.record_neg(
            cat,
            "as2i_native_mint_with_spl_accounts",
            &mut w,
            &[ix],
            &[payer],
            &spl_life.protected_all,
            "AS2I NATIVE_SOL_ASSET_MINT paired with SPL initialize accounts",
        )?;
        // SPL MINT paired with SOL initialize account list
        let mut ix2 = sol_life.init_ix.clone();
        ix2.data[8..40].copy_from_slice(MINT.as_ref());
        let mut w2 = sol_life.init_world_empty.clone();
        rec.record_neg(
            cat,
            "as2i_spl_mint_with_native_accounts",
            &mut w2,
            &[ix2],
            &[payer],
            &sol_life.protected_all,
            "AS2I SPL MINT paired with native-SOL initialize accounts",
        )?;
        // Sending SOL ASQ2 account layout to SPL pool (and vice versa)
        let mut w3 = spl_wd.world.clone();
        rec.record_neg(
            cat,
            "asq2_sol_ix_on_spl_world",
            &mut w3,
            &[sol_wd.carrier_ix.clone(), sol_wd.pool_ix.clone()],
            &[payer],
            &spl_wd.protected,
            "SOL ASQ2 instruction executed against SPL world",
        )?;
    }
    Ok(())
}

/// Positive + systematic conformance/robustness tests for `aspis_upload.so`,
/// `aspis_registry.so`, and verifier `close_checkpoint` + direct `ASQ2`.
fn run_auxiliary_programs(
    elfs: &Elfs,
    rec: &mut Recorder,
    spl_wd: &PaymentFixture,
    payer: &Keypair,
    fee_payer: &Keypair,
) -> Result<()> {
    let payer_pk = kp_pk(payer);
    let fee_payer_pk = kp_pk(fee_payer);

    // A. Direct Verifier ASQ2 positive + close_checkpoint positive & negatives
    {
        let mut w = spl_wd.world.clone();
        w.expire_blockhash();
        let (cu, _, ret) = send_signed_tx(&mut w, &[spl_wd.direct_verifier_ix.clone()], &[payer], STRICT_LIMIT)
            .map_err(|e| anyhow!("direct verifier positive: {e}"))?;
        ensure!(ret.len() == 888, "direct verifier return len {}", ret.len());
        rec.record_pos(
            "valid_lifecycle_and_payments",
            "verifier_direct_ASQ2_spl_wd",
            "aspis_r1_cost_probe_program",
            "ASQ2_direct",
            cu,
            json!({"return_bytes": ret.len()}),
        );

        // close_checkpoint positive
        let ck_seed = "vcheck-close-test";
        let ck_key = Pubkey::create_with_seed(&payer_pk, ck_seed, &VERIFIER)
            .map_err(|e| anyhow!("{e:?}"))?;
        let mut w2 = new_base_svm(elfs, 150, NEG_LIMIT)?;
        put(&mut w2, payer_pk, SYSTEM, 100_000_000, vec![])?;
        put(&mut w2, fee_payer_pk, SYSTEM, 100_000_000, vec![])?;
        put(&mut w2, ck_key, VERIFIER, 50_000_000, vec![0xab; 1768])?;
        let mut close_data = vec![7u8, ck_seed.len() as u8];
        close_data.extend_from_slice(ck_seed.as_bytes());
        let close_ix = Instruction {
            program_id: addr(VERIFIER),
            accounts: vec![meta(ck_key, false, true), meta(payer_pk, true, true)],
            data: close_data,
        };
        let w2_base = w2.clone();
        let (ccu, _, _) = send_signed_tx(&mut w2, &[close_ix.clone()], &[payer], STRICT_LIMIT)
            .map_err(|e| anyhow!("close_checkpoint positive: {e}"))?;
        ensure!(w2.get_account(&addr(ck_key)).map(|a| a.lamports).unwrap_or(0) == 0);
        rec.record_pos(
            "valid_lifecycle_and_payments",
            "verifier_close_checkpoint",
            "aspis_r1_cost_probe_program",
            "close_checkpoint",
            ccu,
            json!({}),
        );

        // close_checkpoint negatives: wrong seed, swapped accounts, duplicate, base not signer, wrong owner, readonly ckpt, readonly base
        let prot = vec![ck_key];
        let ck_cases: Vec<(&str, Instruction, Vec<&Keypair>, Option<Box<dyn Fn(&mut LiteSVM)>>)> = vec![
            ("wrong_seed", { let mut i = close_ix.clone(); i.data[2] ^= 1; i }, vec![payer], None),
            ("swapped_accounts", { let mut i = close_ix.clone(); i.accounts.swap(0, 1); i }, vec![payer], None),
            ("dup_accounts", { let mut i = close_ix.clone(); i.accounts[0] = i.accounts[1].clone(); i }, vec![payer], None),
            ("base_not_signer", { let mut i = close_ix.clone(); i.accounts[1].is_signer = false; i }, vec![fee_payer], None),
            ("ckpt_readonly", { let mut i = close_ix.clone(); i.accounts[0].is_writable = false; i }, vec![payer], None),
            ("base_readonly", { let mut i = close_ix.clone(); i.accounts[1].is_writable = false; i }, vec![fee_payer, payer], None),
            ("wrong_owner", close_ix.clone(), vec![payer], Some(Box::new(move |s| { let _ = put(s, ck_key, FOREIGN_PROG, 50_000_000, vec![0xab; 1768]); }))),
        ];
        for (lbl, ix, signers, mut_world) in ck_cases {
            let mut wt = w2_base.clone();
            if let Some(f) = mut_world {
                f(&mut wt);
            }
            rec.record_neg(
                "account_order_owner_signer_writable",
                &format!("verifier_close_ckpt_{lbl}"),
                &mut wt,
                &[ix],
                &signers,
                &prot,
                &format!("verifier close_checkpoint negative: {lbl}"),
            )?;
        }
    }

    // B. Upload program (`aspis_upload.so`) robustness negatives
    {
        let seed = "upload-neg-seed";
        let target = Pubkey::create_with_seed(&payer_pk, seed, &UPLOAD_PROG)
            .map_err(|e| anyhow!("{e:?}"))?;
        let mut w = new_base_svm(elfs, 150, NEG_LIMIT)?;
        put(&mut w, payer_pk, SYSTEM, 100_000_000, vec![])?;
        put(&mut w, fee_payer_pk, SYSTEM, 100_000_000, vec![])?;
        put(&mut w, target, UPLOAD_PROG, 50_000_000, vec![0u8; 64])?;
        let prot = vec![target];
        let good_write = make_upload_write_ix(target, payer_pk, seed, 0, &[1, 2, 3, 4]);
        let good_close = make_upload_close_ix(target, payer_pk, seed);

        // Wrong order, duplicate, base not signer, wrong owner, readonly target, readonly base on close, OOB offset, empty write, bad tag, trailing close bytes
        let cases: Vec<(&str, Instruction, Vec<&Keypair>, bool)> = vec![
            ("write_swapped", { let mut i = good_write.clone(); i.accounts.swap(0, 1); i }, vec![payer], false),
            ("write_dup", { let mut i = good_write.clone(); i.accounts[0] = i.accounts[1].clone(); i }, vec![payer], false),
            ("write_unsigned", { let mut i = good_write.clone(); i.accounts[1].is_signer = false; i }, vec![fee_payer], false),
            ("write_target_ro", { let mut i = good_write.clone(); i.accounts[0].is_writable = false; i }, vec![payer], false),
            ("write_wrong_owner", good_write.clone(), vec![payer], true),
            ("write_oob_end", make_upload_write_ix(target, payer_pk, seed, 61, &[1, 2, 3, 4]), vec![payer], false),
            ("write_oob_u32_max", make_upload_write_ix(target, payer_pk, seed, u32::MAX, &[1]), vec![payer], false),
            ("write_empty_payload", make_upload_write_ix(target, payer_pk, seed, 0, &[]), vec![payer], false),
            ("write_wrong_seed", make_upload_write_ix(target, payer_pk, "other-seed", 0, &[1]), vec![payer], false),
            ("write_bad_tag", { let mut i = good_write.clone(); i.data[0] = 3; i }, vec![payer], false),
            ("close_swapped", { let mut i = good_close.clone(); i.accounts.swap(0, 1); i }, vec![payer], false),
            ("close_dup", { let mut i = good_close.clone(); i.accounts[0] = i.accounts[1].clone(); i }, vec![payer], false),
            ("close_unsigned", { let mut i = good_close.clone(); i.accounts[1].is_signer = false; i }, vec![fee_payer], false),
            ("close_base_ro", { let mut i = good_close.clone(); i.accounts[1].is_writable = false; i }, vec![fee_payer, payer], false),
            ("close_trailing_byte", { let mut i = good_close.clone(); i.data.push(0); i }, vec![payer], false),
        ];
        for (lbl, ix, signers, corrupt_owner) in cases {
            let mut wt = w.clone();
            if corrupt_owner {
                put(&mut wt, target, FOREIGN_PROG, 50_000_000, vec![0u8; 64])?;
            }
            rec.record_neg(
                "account_order_owner_signer_writable",
                &format!("upload_{lbl}"),
                &mut wt,
                &[ix],
                &signers,
                &prot,
                &format!("aspis_upload negative: {lbl}"),
            )?;
        }
    }

    // C. Registry program (`aspis_registry.so`) positive V1 lifecycle + conformance negatives
    {
        let auth_kp = Keypair::new_from_array([0x33; 32]);
        let wrong_auth_kp = Keypair::new_from_array([0x34; 32]);
        let auth_pk = kp_pk(&auth_kp);
        let wrong_auth_pk = kp_pk(&wrong_auth_kp);
        let pool_pda = Pubkey::new_from_array([0x88; 32]);
        let (reg_pda, _) = pool_v1_verifier_registry_address(&REGISTRY, &pool_pda);
        let (ent_pda, _) = pool_v1_verifier_entry_address(&REGISTRY, &pool_pda, &PROFILE, &RELEASE);

        let mut w = new_base_svm(elfs, 150, NEG_LIMIT)?;
        put(&mut w, payer_pk, SYSTEM, 100_000_000_000, vec![])?;
        put(&mut w, fee_payer_pk, SYSTEM, 100_000_000_000, vec![])?;
        put(&mut w, auth_pk, SYSTEM, 10_000_000, vec![])?;
        put(&mut w, wrong_auth_pk, SYSTEM, 10_000_000, vec![])?;
        let prot = vec![reg_pda, ent_pda];

        // 1. Initialize
        let init_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![
                meta(reg_pda, false, true),
                meta(auth_pk, true, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_initialize_registry_v1(pool_pda.to_bytes(), POLICY, 10).to_vec(),
        };
        // Negatives before Initialize: swapped accounts, duplicate accounts, unsigned auth, truncated data
        for (lbl, ix, signers) in [
            ("init_swap_0_1", { let mut i = init_ix.clone(); i.accounts.swap(0, 1); i }, vec![payer, &auth_kp]),
            ("init_dup_1_2", { let mut i = init_ix.clone(); i.accounts[2].pubkey = i.accounts[1].pubkey; i }, vec![&auth_kp]),
            ("init_auth_unsigned", { let mut i = init_ix.clone(); i.accounts[1].is_signer = false; i }, vec![fee_payer, payer]),
            ("init_truncated", { let mut i = init_ix.clone(); i.data.pop(); i }, vec![payer, &auth_kp]),
        ] {
            let mut wt = w.clone();
            rec.record_neg(
                "account_order_owner_signer_writable",
                &format!("registry_{lbl}"),
                &mut wt,
                &[ix],
                &signers,
                &prot,
                &format!("aspis_registry {lbl}"),
            )?;
        }
        w.expire_blockhash();
        let (cu_i, _, _) = send_signed_tx(&mut w, &[init_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry init: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_initialize", "aspis_registry", "Initialize", cu_i, json!({}));

        // 2. ScheduleProfile (activation_slot = 160 >= 150 + 10)
        let sched_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![
                meta(reg_pda, false, true),
                meta(ent_pda, false, true),
                meta(auth_pk, true, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_schedule_profile_v1(
                0,
                VERIFIER.to_bytes(),
                PROFILE,
                RELEASE,
                POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                160,
            )
            .to_vec(),
        };
        // Negatives: wrong authority, wrong generation, delay too short (159), swapped accounts, duplicate
        for (lbl, ix, signers) in [
            ("sched_wrong_auth", { let mut i = sched_ix.clone(); i.accounts[2] = meta(wrong_auth_pk, true, false); i }, vec![payer, &wrong_auth_kp]),
            ("sched_bad_gen", { let mut i = sched_ix.clone(); i.data = encode_schedule_profile_v1(1, VERIFIER.to_bytes(), PROFILE, RELEASE, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, 160).to_vec(); i }, vec![payer, &auth_kp]),
            ("sched_short_delay", { let mut i = sched_ix.clone(); i.data = encode_schedule_profile_v1(0, VERIFIER.to_bytes(), PROFILE, RELEASE, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, 159).to_vec(); i }, vec![payer, &auth_kp]),
            ("sched_swap_0_1", { let mut i = sched_ix.clone(); i.accounts.swap(0, 1); i }, vec![payer, &auth_kp]),
            ("sched_dup_0_1", { let mut i = sched_ix.clone(); i.accounts[1] = i.accounts[0].clone(); i }, vec![payer, &auth_kp]),
        ] {
            let mut wt = w.clone();
            rec.record_neg(
                "account_order_owner_signer_writable",
                &format!("registry_{lbl}"),
                &mut wt,
                &[ix],
                &signers,
                &prot,
                &format!("aspis_registry {lbl}"),
            )?;
        }
        w.expire_blockhash();
        let (cu_s, _, _) = send_signed_tx(&mut w, &[sched_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry schedule: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_schedule", "aspis_registry", "ScheduleProfile", cu_s, json!({}));

        // 3. Pause (gen 1 -> 2), Unpause (gen 2 -> 3)
        let pause_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![meta(reg_pda, false, true), meta(auth_pk, true, false)],
            data: encode_simple_mutation_v1(RegistryMutationOpcodeV1::Pause, 1).unwrap().to_vec(),
        };
        w.expire_blockhash();
        let (cu_p, _, _) = send_signed_tx(&mut w, &[pause_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry pause: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_pause", "aspis_registry", "Pause", cu_p, json!({}));

        let unpause_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![meta(reg_pda, false, true), meta(auth_pk, true, false)],
            data: encode_simple_mutation_v1(RegistryMutationOpcodeV1::Unpause, 2).unwrap().to_vec(),
        };
        w.expire_blockhash();
        let (cu_u, _, _) = send_signed_tx(&mut w, &[unpause_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry unpause: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_unpause", "aspis_registry", "Unpause", cu_u, json!({}));

        // 4. Activate before slot 160 must fail; after warping to 160 must succeed (gen 3 -> 4)
        let act_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![meta(reg_pda, false, true), meta(ent_pda, false, true), meta(auth_pk, true, false)],
            data: encode_simple_mutation_v1(RegistryMutationOpcodeV1::Activate, 3).unwrap().to_vec(),
        };
        {
            let mut wt = w.clone();
            rec.record_neg(
                "account_order_owner_signer_writable",
                "registry_activate_too_early",
                &mut wt,
                &[act_ix.clone()],
                &[payer, &auth_kp],
                &prot,
                "aspis_registry Activate before activation_slot",
            )?;
        }
        w.warp_to_slot(160);
        w.expire_blockhash();
        let (cu_a, _, _) = send_signed_tx(&mut w, &[act_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry activate: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_activate", "aspis_registry", "Activate", cu_a, json!({}));

        // 5. Schedule + Activate a compatible replacement entry (gen 4 -> 5 -> 6), then Retire entry 1 (gen 6 -> 7) and Freeze (gen 7 -> 8)
        let mut release2 = RELEASE;
        release2[0] ^= 0xff;
        let (ent2_pda, _) = pool_v1_verifier_entry_address(&REGISTRY, &pool_pda, &PROFILE, &release2);
        let prot3 = vec![reg_pda, ent_pda, ent2_pda];
        let sched2_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![
                meta(reg_pda, false, true),
                meta(ent2_pda, false, true),
                meta(auth_pk, true, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_schedule_profile_v1(
                4,
                VERIFIER.to_bytes(),
                PROFILE,
                release2,
                POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                170,
            )
            .to_vec(),
        };
        w.expire_blockhash();
        let (cu_s2, _, _) = send_signed_tx(&mut w, &[sched2_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry schedule replacement: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_schedule_replacement", "aspis_registry", "ScheduleProfile", cu_s2, json!({}));

        w.warp_to_slot(170);
        let act2_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![meta(reg_pda, false, true), meta(ent2_pda, false, true), meta(auth_pk, true, false)],
            data: encode_simple_mutation_v1(RegistryMutationOpcodeV1::Activate, 5).unwrap().to_vec(),
        };
        w.expire_blockhash();
        let (cu_a2, _, _) = send_signed_tx(&mut w, &[act2_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry activate replacement: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_activate_replacement", "aspis_registry", "Activate", cu_a2, json!({}));

        // Retire negatives: self-replacement duplicate and wrong account count (3 instead of 4)
        let ret_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![
                meta(reg_pda, false, true),
                meta(ent_pda, false, true),
                meta(ent2_pda, false, false),
                meta(auth_pk, true, false),
            ],
            data: encode_simple_mutation_v1(RegistryMutationOpcodeV1::Retire, 6).unwrap().to_vec(),
        };
        for (lbl, ix) in [
            ("retire_self_replacement_dup", { let mut i = ret_ix.clone(); i.accounts[2] = meta(ent_pda, false, false); i }),
            ("retire_missing_replacement", { let mut i = ret_ix.clone(); i.accounts.remove(2); i }),
            ("retire_swapped_ret_rep", { let mut i = ret_ix.clone(); i.accounts.swap(1, 2); i }),
        ] {
            let mut wt = w.clone();
            rec.record_neg(
                "account_order_owner_signer_writable",
                &format!("registry_{lbl}"),
                &mut wt,
                &[ix],
                &[payer, &auth_kp],
                &prot3,
                &format!("aspis_registry {lbl}"),
            )?;
        }

        w.warp_to_slot(171);
        w.expire_blockhash();
        let (cu_r, _, _) = send_signed_tx(&mut w, &[ret_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry retire: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_retire", "aspis_registry", "Retire", cu_r, json!({}));

        let freeze_ix = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![meta(reg_pda, false, true), meta(auth_pk, true, false)],
            data: encode_simple_mutation_v1(RegistryMutationOpcodeV1::Freeze, 7).unwrap().to_vec(),
        };
        w.expire_blockhash();
        let (cu_f, _, _) = send_signed_tx(&mut w, &[freeze_ix], &[payer, &auth_kp], STRICT_LIMIT)
            .map_err(|e| anyhow!("registry freeze: {e}"))?;
        rec.record_pos("valid_lifecycle_and_payments", "registry_v1_freeze", "aspis_registry", "Freeze", cu_f, json!({}));

        // Mutation after freeze must fail
        let pause_after_freeze = Instruction {
            program_id: addr(REGISTRY),
            accounts: vec![meta(reg_pda, false, true), meta(auth_pk, true, false)],
            data: encode_simple_mutation_v1(RegistryMutationOpcodeV1::Pause, 8).unwrap().to_vec(),
        };
        let mut wt = w.clone();
        rec.record_neg(
            "account_order_owner_signer_writable",
            "registry_pause_after_freeze",
            &mut wt,
            &[pause_after_freeze],
            &[payer, &auth_kp],
            &prot3,
            "aspis_registry Pause after Freeze",
        )?;
    }
    Ok(())
}

/// Family 10: Seeded deterministic `xoshiro256**` fuzz wave in LiteSVM across all 4 pinned programs.
fn run_randomized_fuzz_wave(
    elfs: &Elfs,
    rec: &mut Recorder,
    fixtures: &[&PaymentFixture],
    spl_life: &LifecycleOutputs,
    payer: &Keypair,
    dep_auth: &Keypair,
) -> Result<()> {
    let cat = "randomized_fuzz_wave";
    let mut prng = Xoshiro256::from_seed(FUZZ_SEED);
    let payer_pk = kp_pk(payer);

    // 10a. 600 mutated ASQ2 proofs & statements across all 8 fixtures (SOL & SPL, transfer & withdrawal)
    for iter in 0..600usize {
        let fix = &fixtures[iter % fixtures.len()];
        let mut w = fix.world.clone();
        let mut ix = fix.pool_ix.clone();
        let mut cix = fix.carrier_ix.clone();
        let mut staged = fix.staged_bytes.clone();
        let mode = prng.usize(7);
        let desc = match mode {
            0 => {
                // Single-bit flip at a random offset in staged_bytes (afterstate or proof)
                let off = prng.usize(STAGED_BYTES);
                let bit = 1u8 << prng.usize(8);
                staged[off] ^= bit;
                put(&mut w, fix.proof_key, UPLOAD_PROG, 500_000_000, staged)?;
                format!("fuzz_asq2[{iter}] fix={} bitflip staged[{off}]^=0x{bit:02x}", fix.label)
            }
            1 => {
                // Multi-byte splice/corruption in proof
                let count = 1 + prng.usize(8);
                for _ in 0..count {
                    let off = prng.usize(STAGED_BYTES);
                    let delta = 1u8.wrapping_add((prng.next_u64() % 255) as u8);
                    staged[off] ^= delta;
                }
                put(&mut w, fix.proof_key, UPLOAD_PROG, 500_000_000, staged)?;
                format!("fuzz_asq2[{iter}] fix={} multi_corrupt({count})", fix.label)
            }
            2 => {
                // Random truncation or extension of staged proof buffer
                let new_len = if prng.usize(2) == 0 {
                    prng.usize(STAGED_BYTES)
                } else {
                    STAGED_BYTES + 1 + prng.usize(512)
                };
                staged.resize(new_len, (prng.next_u64() & 0xff) as u8);
                put(&mut w, fix.proof_key, UPLOAD_PROG, 500_000_000, staged)?;
                format!("fuzz_asq2[{iter}] fix={} resize_proof({new_len})", fix.label)
            }
            3 => {
                // Inject non-canonical M31 (>= P) at a random 4-byte-aligned offset in staged proof
                let word_idx = prng.usize(STAGED_BYTES / 4);
                let off = word_idx * 4;
                let bad = [P, P + 1, 0x8000_1234, u32::MAX][prng.usize(4)];
                staged[off..off + 4].copy_from_slice(&bad.to_le_bytes());
                put(&mut w, fix.proof_key, UPLOAD_PROG, 500_000_000, staged)?;
                format!("fuzz_asq2[{iter}] fix={} noncanon staged[{off}]={bad}", fix.label)
            }
            4 => {
                // Mutate a byte in ASQ2 instruction data (0..433)
                let off = prng.usize(ix.data.len());
                let bit = 1u8 << prng.usize(8);
                ix.data[off] ^= bit;
                format!("fuzz_asq2[{iter}] fix={} ix.data[{off}]^=0x{bit:02x}", fix.label)
            }
            5 => {
                // Mutate a checked byte in the delivery carrier: magic/version/kind (0..6),
                // scheme_id -> 0 (byte 12), or ciphertext suffix (208..len) bound by delivery_digest.
                let sub = prng.usize(3);
                if sub == 0 {
                    let off = prng.usize(6);
                    let bit = 1u8 << prng.usize(8);
                    cix.data[off] ^= bit;
                    format!("fuzz_asq2[{iter}] fix={} carrier_hdr[{off}]^=0x{bit:02x}", fix.label)
                } else if sub == 1 {
                    cix.data[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 0;
                    format!("fuzz_asq2[{iter}] fix={} carrier_scheme=0", fix.label)
                } else {
                    let off = POOL_V2_DELIVERY_RANGE_START
                        + prng.usize(cix.data.len() - POOL_V2_DELIVERY_RANGE_START);
                    let bit = 1u8 << prng.usize(8);
                    cix.data[off] ^= bit;
                    format!("fuzz_asq2[{iter}] fix={} carrier_ct[{off}]^=0x{bit:02x}", fix.label)
                }
            }
            _ => {
                // Warp clock past expiry
                let extra = 1 + (prng.next_u64() % 1_000_000);
                let slot = u64::from(fix.expiry_slot).saturating_add(extra);
                w.warp_to_slot(slot);
                format!("fuzz_asq2[{iter}] fix={} warp_slot({slot})", fix.label)
            }
        };
        rec.record_neg(
            cat,
            &format!("fuzz_asq2_{iter:03}"),
            &mut w,
            &[cix, ix],
            &[payer],
            &fix.protected,
            &desc,
        )?;
    }

    // 10b. 400 mutated account lists / owners / flags across ASQ2
    let sys_addr = addr(SYSTEM);
    let ix_sysvar_addr = addr(solana_program::sysvar::instructions::ID);
    for iter in 0..400usize {
        let fix = &fixtures[iter % fixtures.len()];
        let mut w = fix.world.clone();
        let mut ix = fix.pool_ix.clone();
        let n = ix.accounts.len();
        let mode = prng.usize(4);
        let desc = match mode {
            0 => {
                // Random swap of two distinct account slots
                let a = prng.usize(n);
                let mut b = prng.usize(n - 1);
                if b >= a { b += 1; }
                ix.accounts.swap(a, b);
                format!("fuzz_accts[{iter}] fix={} swap({a},{b})", fix.label)
            }
            1 => {
                // Random duplicate account pair
                let a = prng.usize(n);
                let mut b = prng.usize(n - 1);
                if b >= a { b += 1; }
                ix.accounts[b].pubkey = ix.accounts[a].pubkey;
                ix.accounts[b].is_signer = ix.accounts[a].is_signer;
                format!("fuzz_accts[{iter}] fix={} dup({a}->{b})", fix.label)
            }
            2 => {
                // Random non-payer, non-reserved-key writable flip (skip slot 5 = fee payer,
                // and skip SYSTEM / sysvar::instructions which Solana runtime demotes to readonly)
                let candidates: Vec<usize> = (0..n)
                    .filter(|&k| {
                        k != 5
                            && ix.accounts[k].pubkey != sys_addr
                            && ix.accounts[k].pubkey != ix_sysvar_addr
                    })
                    .collect();
                let slot = candidates[prng.usize(candidates.len())];
                ix.accounts[slot].is_writable = !ix.accounts[slot].is_writable;
                format!("fuzz_accts[{iter}] fix={} flip_writable({slot})", fix.label)
            }
            _ => {
                // Random subset truncation or extra account
                if prng.usize(2) == 0 {
                    let drop_n = 1 + prng.usize(3.min(n));
                    ix.accounts.truncate(n - drop_n);
                    format!("fuzz_accts[{iter}] fix={} drop({drop_n})", fix.label)
                } else {
                    ix.accounts.push(meta(FOREIGN_PROG, false, false));
                    format!("fuzz_accts[{iter}] fix={} push_extra", fix.label)
                }
            }
        };
        rec.record_neg(
            cat,
            &format!("fuzz_accts_{iter:03}"),
            &mut w,
            &[fix.carrier_ix.clone(), ix],
            &[payer],
            &fix.protected,
            &desc,
        )?;
    }

    // 10c. 250 random malformed instruction payloads across Pool, Verifier, Upload, and Registry
    let upload_seed = "fuzz-up";
    let upload_target = Pubkey::create_with_seed(&payer_pk, upload_seed, &UPLOAD_PROG)
        .map_err(|e| anyhow!("{e:?}"))?;
    let mut base_aux = new_base_svm(elfs, 150, NEG_LIMIT)?;
    put(&mut base_aux, payer_pk, SYSTEM, 100_000_000_000, vec![])?;
    put(&mut base_aux, upload_target, UPLOAD_PROG, 50_000_000, vec![0u8; 64])?;
    let aux_prot = vec![upload_target];

    for iter in 0..250usize {
        let len = prng.usize(512);
        let mut data = vec![0u8; len];
        prng.fill_bytes(&mut data);
        match iter % 4 {
            0 => {
                // Pool random bytes on SPL world
                let fix = &fixtures[3];
                let mut w = fix.world.clone();
                let mut ix = fix.pool_ix.clone();
                ix.data = data;
                rec.record_neg(
                    cat,
                    &format!("fuzz_pool_raw_{iter:03}"),
                    &mut w,
                    &[ix],
                    &[payer],
                    &fix.protected,
                    &format!("random {len}-byte Pool instruction"),
                )?;
            }
            1 => {
                // Direct Verifier random bytes
                let fix = &fixtures[3];
                let mut w = fix.world.clone();
                let mut ix = fix.direct_verifier_ix.clone();
                ix.data = data;
                rec.record_neg(
                    cat,
                    &format!("fuzz_verifier_raw_{iter:03}"),
                    &mut w,
                    &[ix],
                    &[payer],
                    &fix.protected,
                    &format!("random {len}-byte Verifier instruction"),
                )?;
            }
            2 => {
                // Upload random bytes (avoid accidentally forming valid Write/Close with matching seed!)
                if !data.is_empty() && (data[0] == UPLOAD_WRITE_TAG || data[0] == UPLOAD_CLOSE_TAG) {
                    data[0] = 0xfe;
                }
                let mut w = base_aux.clone();
                let ix = Instruction {
                    program_id: addr(UPLOAD_PROG),
                    accounts: vec![meta(upload_target, false, true), meta(payer_pk, true, true)],
                    data,
                };
                rec.record_neg(
                    cat,
                    &format!("fuzz_upload_raw_{iter:03}"),
                    &mut w,
                    &[ix],
                    &[payer],
                    &aux_prot,
                    &format!("random {len}-byte Upload instruction"),
                )?;
            }
            _ => {
                // Registry random bytes
                let mut w = base_aux.clone();
                let ix = Instruction {
                    program_id: addr(REGISTRY),
                    accounts: vec![meta(upload_target, false, true), meta(payer_pk, true, true)],
                    data,
                };
                rec.record_neg(
                    cat,
                    &format!("fuzz_registry_raw_{iter:03}"),
                    &mut w,
                    &[ix],
                    &[payer],
                    &aux_prot,
                    &format!("random {len}-byte Registry instruction"),
                )?;
            }
        }
    }

    // 10d. 250 mutated AS2D deposits (header bytes 0..64, mint/account swaps, flags)
    for iter in 0..250usize {
        let mut w = spl_life.after_ckpt_world.clone();
        let mut ix = spl_life.deposit_ix.clone();
        let off = prng.usize(64);
        let bit = 1u8 << prng.usize(8);
        // Note: bytes 8..48 are `owner` (canonical M31 limbs) — flipping a bit in `owner` could produce
        // another valid canonical owner! So only mutate non-owner header fields or inject >= P into owner!
        let desc = if (8..48).contains(&off) {
            let limb_off = 8 + ((off - 8) / 4) * 4;
            let bad = [P, P + 1, u32::MAX][prng.usize(3)];
            ix.data[limb_off..limb_off + 4].copy_from_slice(&bad.to_le_bytes());
            format!("fuzz_as2d[{iter}] owner_noncanon[{limb_off}]={bad}")
        } else if (48..52).contains(&off) {
            // Mutate amount to 0 or >= VALUE_LIMIT
            let bad = [0u32, VALUE_LIMIT, P, u32::MAX][prng.usize(4)];
            ix.data[48..52].copy_from_slice(&bad.to_le_bytes());
            format!("fuzz_as2d[{iter}] amount_bad={bad}")
        } else {
            ix.data[off] ^= bit;
            format!("fuzz_as2d[{iter}] hdr[{off}]^=0x{bit:02x}")
        };
        rec.record_neg(
            cat,
            &format!("fuzz_as2d_{iter:03}"),
            &mut w,
            &[ix],
            &[payer, dep_auth],
            &spl_life.protected_all,
            &desc,
        )?;
    }

    Ok(())
}

/// Additional genuine-proof conformance cases:
/// (a) Full end-to-end AS2I -> AS2D -> AS2C -> ASQ2 settlement on 9-decimal and 0-decimal SPL mints,
/// (b) Genuine proof proved with an already-expired slot (`expiry_slot = 100` at clock 150),
/// (c) Genuine proof proved with `expiry_slot = u32::MAX` (accepted at `clock = u32::MAX`,
///     rejected at `clock = 1u64 << 32`),
/// (d) Genuine second distinct valid STARK proof spending an already-consumed nullifier.
fn run_extra_conformance_proofs(
    elfs: &Elfs,
    rec: &mut Recorder,
    cache_dir: &Path,
    payer: &Keypair,
    dep_auth: &Keypair,
    dest_kp: &Keypair,
    payout_kp: &Keypair,
) -> Result<()> {
    let payer_pk = kp_pk(payer);
    let dep_auth_pk = kp_pk(dep_auth);
    let dest_pk = kp_pk(dest_kp);
    let payout_pk = kp_pk(payout_kp);
    let verifier_cpi = format!("{} invoke [2]", VERIFIER);

    // (a) Full end-to-end SPL ASQ2 settlements at decimals = 9 (unit = 10^6) and decimals = 0 (unit = 1)
    for (tag_idx, dec) in [(0u8, 9u8), (1u8, 0u8)] {
        let mut mint_bytes = [0x71u8; 32];
        mint_bytes[0] = 0x71 + tag_idx;
        let test_mint = Pubkey::new_from_array(mint_bytes);
        let test_src = Pubkey::new_from_array([0x78 + tag_idx; 32]);
        let (master_key, _) = pool_v1_pair_forest_master_address(&POOL, &test_mint);
        let lanes: [Pubkey; 8] = core::array::from_fn(|i| {
            pool_v1_pair_forest_lane_address(&POOL, &master_key, i as u8).unwrap().0
        });
        let (vault_key, vault_bump) = pool_v1_vault_token_account_address(&POOL, &master_key);
        let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);
        let unit: u64 = if dec <= 3 { 1 } else { 10u64.pow(u32::from(dec - 3)) };
        let asset_id = M31(200 + u32::from(dec));

        let mut s = new_base_svm(elfs, 150, NEG_LIMIT)?;
        put(&mut s, payer_pk, SYSTEM, 500_000_000_000, vec![])?;
        put(&mut s, dep_auth_pk, SYSTEM, 10_000_000, vec![])?;
        let (reg_key, ent_key) = seed_immutable_registry(&mut s, master_key)?;
        put(&mut s, test_mint, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(dec))?;
        put(&mut s, test_src, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, token_acct_data(test_mint, dep_auth_pk, 50_000 * unit))?;
        put(&mut s, dest_pk, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, token_acct_data(test_mint, payer_pk, 10 * unit))?;
        put(&mut s, payout_pk, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, token_acct_data(test_mint, payer_pk, 5 * unit))?;

        let init = PoolInitializationV1 {
            asset_mint: test_mint.to_bytes(),
            token_program: LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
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
        for l in lanes { init_accs.push(meta(l, false, true)); }
        init_accs.extend([
            meta(test_mint, false, false),
            meta(vault_key, false, true),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            meta(payer_pk, true, true),
            meta(SYSTEM, false, false),
        ]);
        let init_ix = Instruction {
            program_id: addr(POOL),
            accounts: init_accs,
            data: encode_pair_forest_initialize_w24_instruction(&init).map_err(|e| anyhow!("{e:?}"))?.to_vec(),
        };
        send_signed_tx(&mut s, &[init_ix], &[payer], STRICT_LIMIT).map_err(|e| anyhow!("extra dec{dec} init: {e}"))?;

        let mut rng = LcgRng(0x2026_1226_1000 + u64::from(dec));
        let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();
        let nk = rng.digest24();
        let owner = derive_owner_key_24(&nk);
        let salt = derive_deposit_salt_24(0, 0);
        let cm = note_commitment_24(&owner, 1_000, asset_id, &salt);
        let pair_leaf = PairLeafWitness24::single_output(cm).map_err(|_| anyhow!("pl"))?;
        for l in 0..8u8 {
            let amt = if l == 0 { 1_000u32 } else { 1u32 };
            let ow = if l == 0 { owner } else { derive_owner_key_24(&rng.digest24()) };
            let l_salt = derive_deposit_salt_24(l, 0);
            let l_cm = note_commitment_24(&ow, amt, asset_id, &l_salt);
            let l_pl = PairLeafWitness24::single_output(l_cm).map_err(|_| anyhow!("pl"))?;
            let page0 = pool_v1_root_page_address(&POOL, &lanes[usize::from(l)], 0).0;
            let dix = Instruction {
                program_id: addr(POOL),
                accounts: vec![
                    meta(master_key, false, false),
                    meta(lanes[usize::from(l)], false, true),
                    meta(page0, false, true),
                    meta(test_mint, false, false),
                    meta(test_src, false, true),
                    meta(dep_auth_pk, true, false),
                    meta(vault_key, false, true),
                    meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                    meta(payer_pk, true, true),
                    meta(SYSTEM, false, false),
                ],
                data: encode_pair_forest_deposit_w24_instruction(&ow, amt, l, 0)?.to_vec(),
            };
            s.expire_blockhash();
            send_signed_tx(&mut s, &[dix], &[payer, dep_auth], STRICT_LIMIT).map_err(|e| anyhow!("extra dec{dec} dep{l}: {e}"))?;
            lane_leaves[usize::from(l)].push(l_pl.leaf_digest());
        }

        let (ckpt0_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 0);
        let mut ck_accs = vec![meta(master_key, false, true)];
        for l in lanes { ck_accs.push(meta(l, false, false)); }
        ck_accs.extend([meta(ckpt0_key, false, true), meta(payer_pk, true, true), meta(SYSTEM, false, false)]);
        let ck_ix = Instruction {
            program_id: addr(POOL),
            accounts: ck_accs,
            data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
        };
        s.expire_blockhash();
        send_signed_tx(&mut s, &[ck_ix], &[payer], STRICT_LIMIT).map_err(|e| anyhow!("extra dec{dec} ckpt: {e}"))?;
        let ckpt0 = PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0_key)).unwrap().data).map_err(|_| anyhow!("ckpt"))?;
        let lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
            PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data).unwrap().tree.root
        });

        let mem_sibs = compute_lane_merkle_siblings(&lane_leaves[0], 0, lane_roots[0])?;
        let super_sibs = compute_super_root_siblings(&lane_roots, 0);
        let input_w = PairInputNoteWitness24 {
            nullifier_key: nk,
            value: 1_000,
            salt,
            pair_leaf,
            selected_second: false,
            membership_siblings: mem_sibs,
            membership_index: 0,
            input_lane: 0,
            super_root_siblings: super_sibs,
        };
        let nullifier = derive_nullifier_24(&nk, &salt);
        let (change_salt, _) = derive_output_salts_24(&nk, &salt);
        let output_lane = pair_forest_output_lane_24(&nullifier).map_err(|_| anyhow!("out lane"))?;
        let lane_key = lanes[usize::from(output_lane)];
        let (page_key, page_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
        let nf_bytes = encode_digest24_canonical(&nullifier);
        let (marker_key, _) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes).map_err(|e| anyhow!("{e:?}"))?;
        let live_lane = PairForestLaneState24::decode(&s.get_account(&addr(lane_key)).unwrap().data).map_err(|_| anyhow!("ll"))?;
        let snapshot = PairLiveSnapshot24 {
            pool: master_key.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: live_lane.tree.next_leaf_index,
            next_pair_index: live_lane.tree.next_leaf_index,
            current_root: live_lane.tree.root,
            frontier: live_lane.tree.frontier,
        };
        let (carrier_data, delivery_digest) = make_carrier_payload(true);
        let make_wd = |wd_amt: u32, exp: u32, tag: &str| -> Result<(Vec<u8>, Instruction, Instruction, Pubkey)> {
            let chg_w = OutputNoteWitness24 { owner_key: derive_owner_key_24(&[M31(9); 10]), value: 1_000 - wd_amt - 37 };
            let pub_w = WithdrawalPublic24 {
                pool: master_key.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: ckpt0.global_root,
                nullifier,
                asset_id,
                amount: wd_amt,
                destination_token_account: dest_pk.to_bytes(),
                change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt),
                fee_amount: 37,
                fee_payout_token_account: payout_pk.to_bytes(),
                delivery_digest,
                expiry_slot: exp,
            };
            let (tr, st) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 0).map_err(|_| anyhow!("wt"))?;
            let pr = prove_or_load(cache_dir, tag, &st, &tr)?;
            let mut staged = Vec::with_capacity(STAGED_BYTES);
            staged.extend_from_slice(&st.transition.candidate_afterstate.encode());
            staged.extend_from_slice(&pr);
            let pkey = Pubkey::create_with_seed(&payer_pk, tag, &UPLOAD_PROG).map_err(|e| anyhow!("{e:?}"))?;
            let req = PairForestTerminalRequest24 {
                verifier_profile: PROFILE,
                verifier_release: RELEASE,
                pool: POOL.to_bytes(),
                output_lane,
                checkpoint_sequence: 0,
                payment: st.payment,
            };
            let mut data = req.encode().map_err(|_| anyhow!("enc"))?.to_vec();
            data.extend_from_slice(&[page_bump, 0u8, vault_auth_bump, vault_bump]);
            let pix = Instruction {
                program_id: addr(POOL),
                accounts: vec![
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
                    meta(pkey, false, false),
                    meta(test_mint, false, false),
                    meta(vault_key, false, true),
                    meta(dest_pk, false, true),
                    meta(auth_key, false, false),
                    meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                    meta(payout_pk, false, true),
                    meta(VCHECK, false, false),
                    meta(solana_program::sysvar::instructions::ID, false, false),
                ],
                data,
            };
            let cix = Instruction {
                program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
                accounts: vec![meta(payer_pk, true, false)],
                data: carrier_data.clone(),
            };
            Ok((staged, cix, pix, pkey))
        };

        let prot = vec![master_key, ckpt0_key, lane_key, page_key, marker_key, vault_key, dest_pk, payout_pk];
        let (staged_ok, cix_ok, pix_ok, pkey_ok) = make_wd(250, 300, &format!("ex-dec{dec}-ok"))?;
        put(&mut s, pkey_ok, UPLOAD_PROG, 500_000_000, staged_ok)?;

        // For dec == 9, also test genuine proofs for: (b) expiry=100 in past, (c) expiry=u32::MAX, and (d) distinct 2nd valid proof reusing nullifier!
        if dec == 9 {
            // (b) Proved with expiry=100, already expired at clock 150
            let (st_past, c_past, p_past, pk_past) = make_wd(250, 100, "ex-past-100")?;
            let mut wp = s.clone();
            put(&mut wp, pk_past, UPLOAD_PROG, 500_000_000, st_past)?;
            let err = rec.record_neg(
                "expired_payments",
                "genuine_proof_proved_in_past_expiry100",
                &mut wp,
                &[c_past, p_past],
                &[payer],
                &prot,
                "genuine valid proof with expiry_slot=100 submitted at clock 150",
            )?;
            if !err.contains(EXPIRED_CODE_STR) || err.contains(&verifier_cpi) {
                rec.record_anomaly("expired_payments", "genuine_proof_proved_in_past_expiry100", "wrong_layer", &err);
            }

            // (c) Proved with expiry=u32::MAX: accepted at clock=u32::MAX, rejected at clock=2^32
            let (st_max, c_max, p_max, pk_max) = make_wd(250, u32::MAX, "ex-max-u32")?;
            let mut wm_ok = s.clone();
            put(&mut wm_ok, pk_max, UPLOAD_PROG, 500_000_000, st_max.clone())?;
            wm_ok.warp_to_slot(u64::from(u32::MAX));
            wm_ok.expire_blockhash();
            match send_signed_tx(&mut wm_ok, &[c_max.clone(), p_max.clone()], &[payer], NEG_LIMIT) {
                Ok((cu, _, _)) => rec.record_pos(
                    "expired_payments",
                    "genuine_proof_expiry_u32_max_at_u32_max",
                    "aspis_pool+verifier",
                    "ASQ2",
                    cu,
                    json!({"decimals": dec, "vault_auth_bump": vault_auth_bump, "expiry_slot": u32::MAX}),
                ),
                Err(e) => rec.record_anomaly("expired_payments", "genuine_proof_expiry_u32_max_at_u32_max", "rejected", &e),
            }
            let mut wm_exp = s.clone();
            put(&mut wm_exp, pk_max, UPLOAD_PROG, 500_000_000, st_max)?;
            wm_exp.warp_to_slot(1u64 << 32);
            let err2 = rec.record_neg(
                "expired_payments",
                "genuine_proof_expiry_u32_max_past_u32_range",
                &mut wm_exp,
                &[c_max, p_max],
                &[payer],
                &prot,
                "genuine valid proof with expiry_slot=u32::MAX submitted at clock 2^32",
            )?;
            if !err2.contains(EXPIRED_CODE_STR) || err2.contains(&verifier_cpi) {
                rec.record_anomaly("expired_payments", "genuine_proof_expiry_u32_max_past_u32_range", "wrong_layer", &err2);
            }
        }

        // Settle the primary withdrawal on this multi-decimal pool and verify exact base-unit deltas!
        let v0 = token_balance(&s, vault_key, false);
        let d0 = token_balance(&s, dest_pk, false);
        let p0 = token_balance(&s, payout_pk, false);
        s.expire_blockhash();
        let (cu, _, _) = send_signed_tx(&mut s, &[cix_ok, pix_ok], &[payer], NEG_LIMIT)
            .map_err(|e| anyhow!("extra dec{dec} ASQ2: {e}"))?;
        ensure!(
            v0 - token_balance(&s, vault_key, false) == 287 * unit
                && token_balance(&s, dest_pk, false) - d0 == 250 * unit
                && token_balance(&s, payout_pk, false) - p0 == 37 * unit,
            "extra dec{dec}: base-unit delta mismatch"
        );
        rec.record_pos(
            "spl_mint_and_decimals",
            &format!("valid_spl_dec{dec}_ASQ2_withdrawal_fee37"),
            "aspis_pool+verifier",
            "ASQ2",
            cu,
            json!({"decimals": dec, "unit": unit, "vault_auth_bump": vault_auth_bump}),
        );

        // (d) For dec == 9, submit a SECOND distinct genuine valid STARK proof (different amount=200!) spending the SAME nullifier!
        if dec == 9 {
            let (st_dup, c_dup, p_dup, pk_dup) = make_wd(200, 300, "ex-dup-nf")?;
            let mut wd2 = s.clone();
            put(&mut wd2, pk_dup, UPLOAD_PROG, 500_000_000, st_dup)?;
            let err_dup = rec.record_neg(
                "nullifier_reuse",
                "genuine_second_distinct_proof_same_nullifier",
                &mut wd2,
                &[c_dup, p_dup],
                &[payer],
                &prot,
                "second genuine valid STARK proof (amount=200) reusing already-consumed nullifier",
            )?;
            if err_dup.contains(&verifier_cpi) {
                rec.record_anomaly("nullifier_reuse", "genuine_second_distinct_proof_same_nullifier", "reached_verifier_cpi", &err_dup);
            }
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() >= 8,
        "usage: v2_pin6_fuzz6 <pool.so> <verifier.so> <registry.so> <upload.so> <spl_noop.so> <out.json> <cache_dir>"
    );

    let elfs = Elfs {
        pool: fs::read(&args[1])?,
        verifier: fs::read(&args[2])?,
        registry: fs::read(&args[3])?,
        upload: fs::read(&args[4])?,
        noop: fs::read(&args[5])?,
    };
    let out_path = Path::new(&args[6]);
    let cache_dir = Path::new(&args[7]);

    // Verify exact pinned V2-PIN-6 ELF hashes before running anything!
    let pool_sha = sha_hex(&elfs.pool);
    let verifier_sha = sha_hex(&elfs.verifier);
    let registry_sha = sha_hex(&elfs.registry);
    let upload_sha = sha_hex(&elfs.upload);
    ensure!(pool_sha == PIN6_POOL_SHA, "pool ELF sha256 mismatch: {pool_sha}");
    ensure!(verifier_sha == PIN6_VERIFIER_SHA, "verifier ELF sha256 mismatch: {verifier_sha}");
    ensure!(registry_sha == PIN6_REGISTRY_SHA, "registry ELF sha256 mismatch: {registry_sha}");
    ensure!(upload_sha == PIN6_UPLOAD_SHA, "upload ELF sha256 mismatch: {upload_sha}");

    // Deterministic simulator keypairs (never touches real wallet/key files).
    let payer = Keypair::new_from_array([0x11; 32]);
    let fee_payer = Keypair::new_from_array([0x12; 32]);
    let dep_auth = Keypair::new_from_array([0x13; 32]);
    let dest_kp = Keypair::new_from_array([0x14; 32]);
    let payout_kp = Keypair::new_from_array([0x15; 32]);
    let src_kp = Keypair::new_from_array([0x16; 32]);

    let mut rec = Recorder::new();
    println!("Running V2-PIN-6 LiteSVM conformance and robustness suite...");

    // 1. Valid SOL & SPL lifecycles (zero pre-seeded pool state, proofs staged via aspis_upload)
    let sol_life = run_lifecycle_and_capture(
        &elfs, &mut rec, cache_dir, &payer, &fee_payer, &dep_auth, &dest_kp, &payout_kp, &src_kp,
        true, 0x2026_1226_0001,
    )?;
    let spl_life = run_lifecycle_and_capture(
        &elfs, &mut rec, cache_dir, &payer, &fee_payer, &dep_auth, &dest_kp, &payout_kp, &src_kp,
        false, 0x2026_1226_0002,
    )?;
    println!("  [1/10] valid_lifecycle_and_payments done");

    let sol_wd = &sol_life.fixtures[3]; // SOL-withdrawal-fee37
    let spl_tr = &spl_life.fixtures[1]; // SPL-transfer-fee37
    let spl_wd = &spl_life.fixtures[3]; // SPL-withdrawal-fee37

    // 2. Truncated & malformed proofs / instructions
    run_truncated_and_malformed(&mut rec, spl_wd, sol_wd, &payer)?;
    println!("  [2/10] truncated_and_malformed_proof done");

    // 3. Single-bit flips at every proof section boundary (Withdrawal + PrivateTransfer)
    run_section_boundary_bitflips(&mut rec, spl_wd, spl_tr, &payer)?;
    println!("  [3/10] section_boundary_bitflips done");

    // 4. Non-canonical field elements (>= P)
    run_non_canonical_fields(&mut rec, spl_wd, spl_tr, &spl_life, &payer, &dep_auth)?;
    println!("  [4/10] non_canonical_field_elements done");

    // 5. Wrong account order, owner, signer, writable flags
    run_account_order_owner_signer_writable(
        &mut rec, spl_wd, sol_wd, &spl_life, &sol_life,
        &payer, &fee_payer, &dep_auth, &dest_kp, &payout_kp, &src_kp,
    )?;
    println!("  [5/10] account_order_owner_signer_writable done");

    // 6. Duplicated accounts (exhaustive pairwise) + wrong counts
    run_duplicated_accounts(&mut rec, spl_wd, sol_wd, &spl_life, &sol_life, &payer, &dep_auth)?;
    println!("  [6/10] duplicated_accounts done");

    // 7. Nullifier reuse
    run_nullifier_reuse(&mut rec, &spl_life, &sol_life, spl_wd, &payer)?;
    println!("  [7/10] nullifier_reuse done");

    // 8. Expired payments
    run_expired_payments(&mut rec, spl_wd, sol_wd, &payer)?;
    println!("  [8/10] expired_payments done");

    // 9. SPL mint & decimals mismatches + valid multi-decimal pools
    run_spl_mint_and_decimals(&elfs, &mut rec, spl_wd, sol_wd, &spl_life, &sol_life, &payer, &dep_auth)?;
    println!("  [9/10] spl_mint_and_decimals done");

    // Auxiliary programs (Direct Verifier, close_checkpoint, aspis_upload, aspis_registry)
    run_auxiliary_programs(&elfs, &mut rec, spl_wd, &payer, &fee_payer)?;

    // Extra genuine-proof conformance cases (9-dec/0-dec SPL ASQ2, past expiry, u32::MAX expiry, 2nd valid proof same nullifier)
    run_extra_conformance_proofs(&elfs, &mut rec, cache_dir, &payer, &dep_auth, &dest_kp, &payout_kp)?;

    // 10. Seeded deterministic fuzz wave across all 4 programs
    let mut all_fixtures: Vec<&PaymentFixture> = Vec::new();
    all_fixtures.extend(sol_life.fixtures.iter());
    all_fixtures.extend(spl_life.fixtures.iter());
    run_randomized_fuzz_wave(&elfs, &mut rec, &all_fixtures, &spl_life, &payer, &dep_auth)?;
    println!("  [10/10] randomized_fuzz_wave done");

    // Aggregate summary
    let mut total_cases = 0usize;
    let mut total_accepted = 0usize;
    let mut total_rejected = 0usize;
    let mut total_anomalies = 0usize;
    let mut total_cu_hits_neg = 0usize;
    let mut cat_json = serde_json::Map::new();
    for (name, st) in &rec.categories {
        total_cases += st.total;
        total_accepted += st.accepted;
        total_rejected += st.rejected;
        total_anomalies += st.anomalies;
        total_cu_hits_neg += st.cu_budget_hits_on_neg;
        cat_json.insert(
            name.clone(),
            json!({
                "total": st.total,
                "accepted": st.accepted,
                "rejected": st.rejected,
                "anomalies": st.anomalies,
                "cu_budget_hits_on_neg": st.cu_budget_hits_on_neg,
                "max_cu": st.max_cu,
                "max_cu_case": st.max_cu_case
            }),
        );
        println!(
            "  {name:<38} total={:<5} accepted={:<4} rejected={:<5} anomalies={:<3} max_cu={}",
            st.total, st.accepted, st.rejected, st.anomalies, st.max_cu
        );
    }

    let report = json!({
        "suite": "v2_pin6_fuzz6",
        "fuzz_seed": format!("0x{FUZZ_SEED:016x}"),
        "signed_cu_limit_valid": STRICT_LIMIT,
        "signed_cu_limit_neg": NEG_LIMIT,
        "elfs": {
            "aspis_pool.so": {"bytes": elfs.pool.len(), "sha256": pool_sha},
            "aspis_r1_cost_probe_program.so": {"bytes": elfs.verifier.len(), "sha256": verifier_sha},
            "aspis_registry.so": {"bytes": elfs.registry.len(), "sha256": registry_sha},
            "aspis_upload.so": {"bytes": elfs.upload.len(), "sha256": upload_sha}
        },
        "totals": {
            "total_cases": total_cases,
            "accepted": total_accepted,
            "rejected": total_rejected,
            "anomalies": total_anomalies,
            "cu_budget_hits_on_neg": total_cu_hits_neg,
            "max_cu_overall": rec.max_cu_overall,
            "max_cu_case_overall": rec.max_cu_case_overall,
            "max_cu_asq2": rec.max_cu_asq2,
            "max_cu_asq2_case": rec.max_cu_asq2_case
        },
        "categories": cat_json,
        "accepted_cases": rec.accepted_records,
        "anomalies": rec.anomalies
    });
    fs::write(out_path, serde_json::to_string_pretty(&report)? + "\n")?;
    println!(
        "SUMMARY: total={total_cases} accepted={total_accepted} rejected={total_rejected} anomalies={total_anomalies} max_cu_overall={} ({}) max_cu_asq2={} ({})",
        rec.max_cu_overall, rec.max_cu_case_overall, rec.max_cu_asq2, rec.max_cu_asq2_case
    );
    if total_anomalies > 0 {
        println!("ANOMALIES FOUND ({total_anomalies}): see {}", out_path.display());
        for a in &rec.anomalies {
            println!("  ANOMALY: {a}");
        }
        return Err(anyhow!("{total_anomalies} conformance/robustness anomalies detected"));
    }
    Ok(())
}
