//! Deterministic single-key V2-PIN-4 (Option D1) linked proof-fixture generator.
//!
//! From a fresh LiteSVM pool (zero pre-seeded pool state, signature verification enabled,
//! strict `1,299,999`-CU limit, verification and settlement in one transaction per spend):
//!   1. `AS2I` initialise an SPL pool (`asset_id = M31(77)`).
//!   2. `AS2D` v2 deposit note `A` (`1,000` units) to Account 1 (`owner_1`, lane 0, index 0)
//!      with Pool-derived deposit salt `derive_deposit_salt_24(0, 0)`. (Minimal `1`-unit setup
//!      deposits initialise root page 0 in lanes `1..=7`, matching `v2_pin4_lifecycle_matrix.rs`.)
//!      `AS2C` checkpoint 0.
//!   3. `ASQ2` `PrivateTransfer` spending `A` (fee `37`): recipient note `R` (`600` units) to
//!      Account 2 (`owner_2`, `recipient_salt_1`) and change note `C1` (`363` units) back to
//!      Account 1 (`owner_1`, `change_salt_1`).
//!      `AS2C` checkpoint 1.
//!   4. `ASQ2` `Withdrawal` spending `C1` (`selected_second = true`, 2-output pair leaf from
//!      step 3, fee `37`, withdrawal `250` units) with change note `C2` (`76` units) back to
//!      Account 1 (`owner_1`, `change_salt_2`).
//!      `AS2C` checkpoint 2.
//!
//! Account 1 follows the wallet single-key derivation (`derive_identity_key_24` matching
//! `docs/v2-128/wallet/src/note_format_v2.rs`). Every proof is natively verified (including
//! `CanonicalPublicSlices`, `check_proof_guard_f5`, `round_ranks_f5`, `trace_guard_w24`,
//! Merkle multiproof counts, and non-M OOD checks) and tested against all 672 mutations of
//! `v2_record_fixture.rs`. Each settled spend is replay-tested to confirm rejection with
//! unchanged protected state.
//!
//! Usage:
//!   v2_pin4_chain_fixtures <aspis_pool.so> <verifier.so> <spl_noop.so> <out_dir>
//!
//! Environment:
//!   SIM_SIGNER  Path to the simulator signer keypair (used only to sign transactions;
//!               never written to any exported artefact).

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::Quintic as F;
use aspis_core::field::{M31, P};
use aspis_core::Digest32;
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_initialize_w24_instruction,
    pool_v1_pair_forest_nullifier_marker_24_address, NULLIFIER_MARKER_24_BYTES,
    NULLIFIER_MARKER_24_MAGIC,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{
    row_shape_f5, slot_offset, COLS, F_BYTES, G_BYTES, OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT,
    OFF_GEOMETRY, OFF_INACTIVE, OFF_OOD, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1, OFF_SEMANTIC,
    PROOF_BYTES, QUERIES, ROUND_BYTES, SEMANTIC_PREFIX_BYTES, SLOT_NODES, TREE_ARITY, TREE_LEVELS,
};
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;
use aspis_r1_cost_probe::f5w24_rank::{
    check_proof_guard_f5, round_ranks_f5, trace_guard_w24,
};
use aspis_r1_cost_probe::f5w24_verify::{CanonicalPublicSlices, PreparedF5W24};
use aspis_r1_cost_probe::f5w24_weights::PointWeightsF5W24;
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, OutputNoteWitness24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairForestTerminalResult24, PairForestTerminalStatement24, PairInputNoteWitness24,
    PairLeafWitness24, PairLiveSnapshot24, PaymentPublic24, PrivateTransferPublic24,
    WithdrawalPublic24, ROOT_PAGE_24_HEADER_BYTES,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_deposit_salt_24, derive_nullifier_24, derive_nullifier_state_24, derive_output_salts_24,
    derive_owner_key_24, derive_salt_state_from_nullifier_state_24, encode_digest24_canonical,
    extract_packed_salt_24, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, Digest24, DOMAIN_CHANGE_SALT, DOMAIN_RECIPIENT_SALT,
    PAIR_EMPTY_ROOTS_24,
};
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
use std::cell::Cell;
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
    0xdb, 0x47, 0xc8, 0xa2, 0x3d, 0x29, 0x1b, 0x4f, 0x0e, 0x32, 0x1a, 0xf8, 0x2f, 0xe5, 0x66, 0xee,
    0xe7, 0x98, 0x68, 0xe5, 0x79, 0x13, 0x55, 0xe6, 0x53, 0x78, 0x79, 0x52, 0x97, 0x05, 0x19, 0xef,
];
const RELEASE: [u8; 32] = [
    0x84, 0x7c, 0x81, 0xe2, 0xb6, 0xaa, 0xc3, 0xb1, 0x4f, 0x50, 0x58, 0xb7, 0xb9, 0x77, 0xf4, 0x44,
    0x43, 0x14, 0x62, 0xa4, 0xc2, 0xae, 0x07, 0xc5, 0x87, 0x62, 0xe8, 0x53, 0x76, 0xf1, 0x3b, 0x14,
];

/// Matches `IDENTITY_KEY_24_DOMAIN` in `docs/v2-128/wallet/src/note_format_v2.rs`.
const IDENTITY_KEY_24_DOMAIN: &[u8] = b"aspis:v2:identity-nullifier-key:w24:v1";
const ACCT1_SEED_LABEL: &[u8] = b"aspis:v2:pin4:chain-fixture:acct1:v1";
const ACCT2_SEED_LABEL: &[u8] = b"aspis:v2:pin4:chain-fixture:acct2:v1";
const LANE_SETUP_RNG_SEED: u64 = 0x2026_1221_0004_0001;
const DEP_AUTH_SEED: [u8; 32] = [0xD1; 32];
const PROVER_RANDOMNESS_SEED: [u8; 32] = [1u8; 32];
const ASSET_ID: M31 = M31(77);
const UNIT: u64 = 1_000;
const DEPOSIT_A_VALUE: u32 = 1_000;
const TRANSFER_RECIPIENT_VALUE: u32 = 600;
const TRANSFER_FEE: u32 = 37;
const WITHDRAW_AMOUNT: u32 = 250;
const WITHDRAW_FEE: u32 = 37;

fn addr(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn sha_bytes(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}

fn hex_of(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

fn sha_hex(b: &[u8]) -> String {
    hex_of(&sha_bytes(b))
}

fn sha_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices {
        h.update(s);
    }
    h.finalize().into()
}

fn digest_json(d: &Digest24) -> Value {
    let bytes = encode_digest24_canonical(d);
    json!({
        "limbs_m31": d.iter().map(|m| m.0).collect::<Vec<u32>>(),
        "bytes_le_hex": hex_of(&bytes),
        "sha256": sha_hex(&bytes),
    })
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

/// Deterministic `derive_identity_key_24` matching `docs/v2-128/wallet/src/note_format_v2.rs`.
fn derive_identity_key_24(account_seed: &[u8; 32]) -> Digest24 {
    let mut blocks = [0u8; 64];
    for (ctr, chunk) in blocks.chunks_exact_mut(32).enumerate() {
        let mut h = Sha256::new();
        h.update(IDENTITY_KEY_24_DOMAIN);
        h.update([ctr as u8]);
        h.update(account_seed);
        chunk.copy_from_slice(&h.finalize());
    }
    let mut out = [M31::ZERO; 10];
    for i in 0..10 {
        let raw = u32::from_le_bytes(blocks[4 * i..4 * i + 4].try_into().unwrap());
        let masked = raw & 0x7fff_ffff;
        out[i] = M31(if masked == P { 0 } else { masked });
    }
    if out[9] == M31::ZERO {
        out[9] = M31::ONE;
    }
    out
}

/// Deterministic keypair from a 32-byte seed (for the SPL depositor token authority).
fn deterministic_keypair(seed: &[u8; 32]) -> Keypair {
    Keypair::new_from_array(*seed)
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

#[derive(Clone, Copy)]
struct CountingDigest<'a> {
    calls: &'a Cell<usize>,
    bytes: &'a Cell<usize>,
    merkle_parent_calls: &'a Cell<usize>,
    leaf_calls: &'a Cell<usize>,
}

impl<'a> Digest32 for CountingDigest<'a> {
    fn digest(&self, inputs: &[&[u8]]) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.digest_into(inputs, &mut out);
        out
    }

    fn digest_into(&self, inputs: &[&[u8]], out: &mut [u8; 32]) {
        let total_len: usize = inputs.iter().map(|s| s.len()).sum();
        self.calls.set(self.calls.get() + 1);
        self.bytes.set(self.bytes.get() + total_len);
        if let Some(first) = inputs.first() {
            if ((first.len() == 2 || first.len() == 34)
                && first[0] == 0x52
                && first[1] == TREE_ARITY as u8)
                || (first.len() == 1 && first[0] == 0x52)
            {
                self.merkle_parent_calls
                    .set(self.merkle_parent_calls.get() + 1);
            } else if first.len() == 2 && first[0] == 0x10 {
                self.leaf_calls.set(self.leaf_calls.get() + 1);
            }
        }
        let mut hasher = Sha256::new();
        for s in inputs {
            hasher.update(s);
        }
        out.copy_from_slice(&hasher.finalize());
    }
}

fn multiproof_counts(indices: &[u32]) -> (usize, usize) {
    let arity = TREE_ARITY as u32;
    let mut row = indices.to_vec();
    let mut sibs = 0usize;
    let mut parents = 0usize;
    for _ in 0..TREE_LEVELS {
        let mut next = Vec::new();
        let mut i = 0;
        while i < row.len() {
            let p = row[i] / arity;
            let mut occ = 0usize;
            while i < row.len() && row[i] / arity == p {
                occ += 1;
                i += 1;
            }
            sibs += TREE_ARITY - occ;
            parents += 1;
            next.push(p);
        }
        row = next;
    }
    (sibs, parents)
}

fn flip_limb(proof: &mut [u8], f_offset: usize, limb: usize) {
    let o = f_offset + 4 * limb;
    let v = u32::from_le_bytes(proof[o..o + 4].try_into().unwrap());
    let nv = if v + 1 < P { v + 1 } else { 0 };
    proof[o..o + 4].copy_from_slice(&nv.to_le_bytes());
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

fn token_balance(s: &LiteSVM, k: Pubkey) -> u64 {
    let a = s.get_account(&addr(k)).expect("account missing");
    u64::from_le_bytes(a.data[64..72].try_into().unwrap())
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

/// Exact native verification + 672-mutation rejection suite matching `v2_record_fixture.rs`.
fn verify_and_mutate_672(
    label: &str,
    stmt: &PairForestTerminalStatement24,
    live_lane: &PairForestLaneState24,
    proof: &[u8],
    joint_ranks: &[usize; 4],
    attempt: u8,
) -> Result<Value> {
    ensure!(proof.len() == PROOF_BYTES, "{label}: unexpected proof length {}", proof.len());
    let hash = LegacyHashFn(HOST_HASH);

    let sha_calls = Cell::new(0usize);
    let sha_bytes = Cell::new(0usize);
    let sha_parents = Cell::new(0usize);
    let sha_leaves = Cell::new(0usize);
    let c_hash = CountingDigest {
        calls: &sha_calls,
        bytes: &sha_bytes,
        merkle_parent_calls: &sha_parents,
        leaf_calls: &sha_leaves,
    };
    f5w24_one_tx::verify_unobserved(stmt, proof, c_hash)
        .map_err(|e| anyhow!("{label}: verify_unobserved failed: {e:?}"))?;

    let pay_bytes = stmt.payment.encode().map_err(|_| anyhow!("pay enc"))?;
    let live_tree_bytes = live_lane.tree.encode();
    let afterstate_bytes = stmt.transition.candidate_afterstate.encode();
    let ok_slices = CanonicalPublicSlices {
        pay_bytes: &pay_bytes,
        live_tree_bytes: &live_tree_bytes,
        afterstate_bytes: &afterstate_bytes,
    };
    f5w24_one_tx::verify_unobserved_with_slices(stmt, Some(ok_slices), proof, hash)
        .map_err(|e| anyhow!("{label}: verify_unobserved_with_slices failed: {e:?}"))?;

    let (guard_joint, guard_base) = check_proof_guard_f5(stmt, proof, hash)
        .map_err(|e| anyhow!("{label}: check_proof_guard_f5 failed: {e:?}"))?;
    ensure!(guard_joint == *joint_ranks, "{label}: joint rank mismatch");
    let exp_base_rank = 35 + 4 * QUERIES;
    ensure!(
        guard_base.iter().all(|&r| r == exp_base_rank),
        "{label}: trace_guard_w24 rank drop: {:?}",
        guard_base
    );

    let mut g = [G::ZERO; COLS];
    let prep = PreparedF5W24::from_proof(stmt, proof, hash, &mut g)
        .map_err(|e| anyhow!("{label}: PreparedF5W24::from_proof failed: {e:?}"))?;
    ensure!(prep.z[0] != prep.z[1] && prep.z[0] != prep.z[2] && prep.z[1] != prep.z[2]);
    ensure!(g[1..COLS].iter().all(|x| x.hi != F::ZERO));
    ensure!(prep.alpha[0].hi != F::ZERO && prep.alpha[1].hi != F::ZERO);
    let rr = round_ranks_f5(&prep.point_alpha);
    ensure!(rr == [271, 1, 271], "{label}: round_ranks mismatch: {:?}", rr);
    let w = PointWeightsF5W24::new(*prep.point_alpha, &prep.z)
        .map_err(|e| anyhow!("{label}: PointWeightsF5W24::new failed: {e:?}"))?;
    let (base_ranks, base_full) = trace_guard_w24(&w, &prep.queries, 3)
        .map_err(|e| anyhow!("{label}: trace_guard_w24 failed: {e:?}"))?;
    ensure!(base_ranks == guard_base && base_full == exp_base_rank);

    let mut c_idx: Vec<u32> = prep.queries.to_vec();
    c_idx.sort_unstable();
    c_idx.dedup();
    let mut f_idx: Vec<u32> = prep.queries.iter().map(|&u| u / 4).collect();
    f_idx.sort_unstable();
    f_idx.dedup();
    let (used_c, par_c) = multiproof_counts(&c_idx);
    let (used_f, par_f) = multiproof_counts(&f_idx);
    ensure!(sha_parents.get() == 2 * par_c + par_f);

    let mut ood_non_m = [0usize; 3];
    for p in 0..3 {
        let base = OFF_OOD + p * COLS * F_BYTES;
        for c in 0..COLS {
            let v = F::from_le_bytes(&proof[base + c * F_BYTES..base + (c + 1) * F_BYTES])
                .ok_or_else(|| anyhow!("ood decode"))?;
            if (v.0[1] | v.0[2] | v.0[3] | v.0[4]) != 0 {
                ood_non_m[p] += 1;
            }
        }
        ensure!(ood_non_m[p] == COLS);
    }

    // 672-mutation suite identical to `v2_record_fixture.rs`.
    let mut tested = 0usize;
    let mut rejected = 0usize;

    {
        let mut check_rej_slices = |slices: CanonicalPublicSlices<'_>, desc: &str| -> Result<()> {
            tested += 1;
            if f5w24_one_tx::verify_unobserved_with_slices(stmt, Some(slices), proof, hash).is_err()
            {
                rejected += 1;
                Ok(())
            } else {
                Err(anyhow!("{label}: slices mutation NOT rejected: {desc}"))
            }
        };
        let mut bad_pay = pay_bytes;
        bad_pay[280] ^= 1;
        check_rej_slices(
            CanonicalPublicSlices {
                pay_bytes: &bad_pay,
                live_tree_bytes: &live_tree_bytes,
                afterstate_bytes: &afterstate_bytes,
            },
            "slices.pay_bytes.delivery_digest",
        )?;
        let mut bad_live = live_tree_bytes;
        bad_live[8] ^= 1;
        check_rej_slices(
            CanonicalPublicSlices {
                pay_bytes: &pay_bytes,
                live_tree_bytes: &bad_live,
                afterstate_bytes: &afterstate_bytes,
            },
            "slices.live_tree_bytes",
        )?;
        let mut bad_after = afterstate_bytes;
        bad_after[8] ^= 1;
        check_rej_slices(
            CanonicalPublicSlices {
                pay_bytes: &pay_bytes,
                live_tree_bytes: &live_tree_bytes,
                afterstate_bytes: &bad_after,
            },
            "slices.afterstate_bytes",
        )?;
    }

    let mut check_rej =
        |mut_proof: &[u8], mut_stmt: &PairForestTerminalStatement24, desc: &str| -> Result<()> {
            tested += 1;
            if f5w24_one_tx::verify_unobserved(mut_stmt, mut_proof, hash).is_err() {
                rejected += 1;
                Ok(())
            } else {
                Err(anyhow!("{label}: mutation NOT rejected: {desc}"))
            }
        };

    // 1. All 4*COLS = 120 row-27 claims (240)
    let r27_off = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES - 4 * COLS * F_BYTES;
    for idx in 0..(4 * COLS) {
        for limb in [0usize, 4usize] {
            let mut m = proof.to_vec();
            flip_limb(&mut m, r27_off + idx * F_BYTES, limb);
            check_rej(&m, stmt, &format!("row27[{idx}].limb[{limb}]"))?;
        }
    }
    // 2. All 3*COLS = 90 simultaneous OOD endpoints (180)
    for p in 0..3 {
        let base = OFF_OOD + p * COLS * F_BYTES;
        for idx in 0..COLS {
            for limb in [0usize, 4usize] {
                let mut m = proof.to_vec();
                flip_limb(&mut m, base + idx * F_BYTES, limb);
                check_rej(&m, stmt, &format!("ood[{p}][{idx}].limb[{limb}]"))?;
            }
        }
    }
    // 3. Semantic sumcheck rounds (all 10 rounds: c0, c1, c_last = 60)
    let sem_round_bytes = row_shape_f5(17).unwrap().1;
    let sem_round_coeffs = sem_round_bytes / F_BYTES;
    let rounds_off = OFF_SEMANTIC + 32 + 17 * 5 + 32 + 20;
    for r in 0..10 {
        let base = rounds_off + r * (5 + sem_round_bytes) + 5;
        for &c_idx in &[0usize, 1usize, sem_round_coeffs - 1] {
            for limb in [0usize, 4usize] {
                let mut m = proof.to_vec();
                flip_limb(&mut m, base + c_idx * F_BYTES, limb);
                check_rej(
                    &m,
                    stmt,
                    &format!("sem_round[{r}].coeff[{c_idx}].limb[{limb}]"),
                )?;
            }
        }
    }
    // 4. Opening fold relation rounds round0 and round1 in G (12)
    let fold_coeffs = ROUND_BYTES / G_BYTES;
    for (name, base) in [("round0", OFF_ROUND0), ("round1", OFF_ROUND1)] {
        for &c_idx in &[0usize, fold_coeffs / 2, fold_coeffs - 1] {
            for half_off in [0usize, 20usize] {
                let mut m = proof.to_vec();
                flip_limb(&mut m, base + c_idx * G_BYTES + half_off, 0);
                check_rej(&m, stmt, &format!("{name}.coeff[{c_idx}].half[{half_off}]"))?;
            }
        }
    }
    // 5. Final 6 quadratic sumcheck rounds in G (24)
    for b in 0..6 {
        for &c_idx in &[0usize, 1usize] {
            for half_off in [0usize, 20usize] {
                let mut m = proof.to_vec();
                flip_limb(&mut m, OFF_CERTIFICATE + 80 * b + 40 * c_idx + half_off, 0);
                check_rej(&m, stmt, &format!("cert[{b}].c{c_idx}.half[{half_off}]"))?;
            }
        }
    }
    // 6. Merkle multiproof mutations across all 3 trees
    let tree_used = [used_c, used_c, used_f];
    for tree in 0..3 {
        let base = slot_offset(tree);
        let cap = SLOT_NODES[tree];
        let used = tree_used[tree];
        let mut m = proof.to_vec();
        m[base] ^= 1;
        check_rej(&m, stmt, &format!("merkle[{tree}].first_sib"))?;
        let mut m = proof.to_vec();
        m[base + (used - 1) * 32 + 31] ^= 1;
        check_rej(&m, stmt, &format!("merkle[{tree}].last_used_sib"))?;
        if used >= 2 {
            let mut m = proof.to_vec();
            let a = m[base..base + 32].to_vec();
            let b = m[base + 32..base + 64].to_vec();
            m[base..base + 32].copy_from_slice(&b);
            m[base + 32..base + 64].copy_from_slice(&a);
            check_rej(&m, stmt, &format!("merkle[{tree}].swap_sib_0_1"))?;
        }
        if used < cap {
            for &tail_off in &[base + used * 32, base + cap * 32 - 1] {
                let mut m = proof.to_vec();
                m[tail_off] = 1;
                check_rej(&m, stmt, &format!("merkle[{tree}].trailing_nonzero[{tail_off}]"))?;
            }
        }
    }
    // 7. Structural byte flips across header, roots, inactive, final, openings, geometry
    let offsets = [
        0usize,
        7,
        8,
        OFF_SEMANTIC,
        OFF_SEMANTIC + 57,
        OFF_INACTIVE,
        OFF_INACTIVE + 20,
        OFF_FOLDED_ROOT,
        OFF_FINAL,
        OFF_FINAL + 20,
        OFF_OPENINGS,
        OFF_OPENINGS + 512,
        OFF_OPENINGS + 532,
        OFF_OPENINGS + 672,
        OFF_OPENINGS + 704,
        OFF_OPENINGS + 736,
        OFF_OPENINGS + 756,
        OFF_OPENINGS + 896,
        OFF_GEOMETRY,
    ];
    for &off in &offsets {
        let mut m = proof.to_vec();
        m[off] ^= 1;
        check_rej(&m, stmt, &format!("byte[{off}]"))?;
    }
    // 7b. Header reserved bytes 9..16 (7)
    for off in 9..16usize {
        let mut m = proof.to_vec();
        m[off] ^= 1;
        check_rej(&m, stmt, &format!("header.reserved[{off}]"))?;
    }
    // 7c. Record tag and length headers for rows 0..=27 (56)
    {
        let mut at = OFF_SEMANTIC + 32;
        for row in 0..=27u8 {
            let size = row_shape_f5(row).unwrap().1;
            let mut m_tag = proof.to_vec();
            m_tag[at] ^= 1;
            check_rej(&m_tag, stmt, &format!("sem_record[{row}].tag"))?;
            let mut m_len = proof.to_vec();
            m_len[at + 1] ^= 1;
            check_rej(&m_len, stmt, &format!("sem_record[{row}].len"))?;
            at += 5 + size;
        }
        ensure!(at == OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES);
    }
    // 8. Non-canonical >= p limb injections
    let mask_sum_off = OFF_SEMANTIC + 32 + 16 * 5 + 32 + 5;
    for &off in &[
        rounds_off + 5,
        OFF_OOD + 600,
        OFF_INACTIVE + 20,
        OFF_ROUND0 + 20,
        OFF_ROUND1 + 20,
        OFF_FINAL + 20,
        OFF_OPENINGS + 756,
        OFF_OPENINGS + 532,
    ] {
        let mut m = proof.to_vec();
        m[off..off + 4].copy_from_slice(&P.to_le_bytes());
        check_rej(&m, stmt, &format!("noncanon_P[{off}]"))?;
    }
    let bad_vals: [(&str, u32); 3] = [
        ("P", P),
        ("0x80000000", 0x8000_0000u32),
        ("0xFFFFFFFF", 0xFFFF_FFFFu32),
    ];
    let item5_offsets: [(&str, usize); 15] = [
        ("chunks32_ood_lo", OFF_OOD),
        ("chunks32_ood_hi", OFF_OOD + 4),
        ("chunks8_rem_0_lo", OFF_OPENINGS - 16),
        ("chunks8_rem_0_hi", OFF_OPENINGS - 12),
        ("chunks8_rem_1_lo", OFF_OPENINGS - 8),
        ("chunks8_rem_1_hi", OFF_OPENINGS - 4),
        ("c1_base_0", OFF_OPENINGS),
        ("c1_base_1", OFF_OPENINGS + 4),
        ("c1_base_last", OFF_OPENINGS + 508),
        ("row16_mask_sum_lo", mask_sum_off),
        ("row16_mask_sum_hi", mask_sum_off + 16),
        ("row27_claim_0", r27_off),
        ("row27_claim_1", r27_off + 4),
        ("certificate_0", OFF_CERTIFICATE),
        ("geometry_0", OFF_GEOMETRY),
    ];
    for &(label_off, off) in &item5_offsets {
        for &(vname, val) in &bad_vals {
            let mut m = proof.to_vec();
            m[off..off + 4].copy_from_slice(&val.to_le_bytes());
            check_rej(&m, stmt, &format!("item5.{label_off}.{vname}"))?;
        }
    }
    // 9. Truncation and extension
    check_rej(&proof[..PROOF_BYTES - 1], stmt, "truncated")?;
    let mut ext = proof.to_vec();
    ext.push(0);
    check_rej(&ext, stmt, "extended")?;
    // 10. Statement mutation (fee 37 -> 0)
    let mut bad_stmt = *stmt;
    match &mut bad_stmt.payment {
        PaymentPublic24::PrivateTransfer(p) => {
            p.fee_amount = 0;
            p.fee_payout_token_account = [0; 32];
        }
        PaymentPublic24::Withdrawal(p) => {
            p.fee_amount = 0;
            p.fee_payout_token_account = [0; 32];
        }
    }
    check_rej(proof, &bad_stmt, "fee_37_to_0")?;

    ensure!(
        tested == 672 && rejected == 672,
        "{label}: expected 672/672 mutations rejected, got {rejected}/{tested}"
    );
    let transcript_calls = sha_calls.get() - sha_parents.get() - sha_leaves.get();
    Ok(json!({
        "attempt": attempt,
        "round_ranks": rr,
        "joint_ranks": joint_ranks,
        "base_trace_guard_rank": base_full,
        "base_trace_guard_cols": COLS - 3,
        "ood_non_m": ood_non_m,
        "queries": prep.queries,
        "used_sibs": [used_c, used_c, used_f],
        "slot_nodes": SLOT_NODES,
        "sha_calls": sha_calls.get(),
        "sha_transcript_calls": transcript_calls,
        "sha_leaf_calls": sha_leaves.get(),
        "sha_parent_calls": sha_parents.get(),
        "sha_bytes": sha_bytes.get(),
        "mutations_rejected": rejected,
        "mutations_tested": tested,
    }))
}

fn lane_json(lane: &PairForestLaneState24, lane_pk: Pubkey) -> Value {
    json!({
        "address": lane_pk.to_string(),
        "lane_id": lane.lane_id,
        "next_leaf_index": lane.tree.next_leaf_index,
        "root": digest_json(&lane.tree.root),
    })
}

fn ckpt_json(ckpt: &PairForestCheckpoint24, ckpt_pk: Pubkey) -> Value {
    json!({
        "address": ckpt_pk.to_string(),
        "sequence": ckpt.sequence,
        "global_root": digest_json(&ckpt.global_root),
    })
}

fn master_json(master_pk: Pubkey, data: &[u8]) -> Result<Value> {
    let m = decode_pool_v1_pair_forest_master_v1(data).map_err(|e| anyhow!("{e:?}"))?;
    Ok(json!({
        "address": master_pk.to_string(),
        "initialized_lane_mask": m.initialized_lane_mask,
        "has_checkpoint": m.has_checkpoint,
        "next_checkpoint_sequence": m.next_checkpoint_sequence,
        "asset_id": m.identity.asset_id.0,
        "raw_bytes": data.len(),
        "raw_sha256": sha_hex(data),
    }))
}

fn write_artefact(out_dir: &Path, name: &str, bytes: &[u8]) -> Result<Value> {
    let path = out_dir.join(name);
    fs::write(&path, bytes)?;
    Ok(json!({
        "file": name,
        "bytes": bytes.len(),
        "sha256": sha_hex(bytes),
    }))
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() == 5,
        "usage: v2_pin4_chain_fixtures <aspis_pool.so> <verifier.so> <spl_noop.so> <out_dir>"
    );
    let pool_elf = fs::read(&args[1])?;
    let verifier_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let out_dir = Path::new(&args[4]);
    fs::create_dir_all(out_dir)?;

    let payer_pk = sim_payer();
    let dep_auth = deterministic_keypair(&DEP_AUTH_SEED);
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());

    // Real wallet single-key derivation (Account 1 and Account 2).
    let acct1_seed = sha_bytes(ACCT1_SEED_LABEL);
    let acct2_seed = sha_bytes(ACCT2_SEED_LABEL);
    let nk1 = derive_identity_key_24(&acct1_seed);
    let owner1 = derive_owner_key_24(&nk1);
    let nk2 = derive_identity_key_24(&acct2_seed);
    let owner2 = derive_owner_key_24(&nk2);
    ensure!(nk1 != nk2 && owner1 != owner2);

    let (master_key, _master_bump) = pool_v1_pair_forest_master_address(&POOL, &MINT);
    let lanes: [Pubkey; 8] = core::array::from_fn(|i| {
        pool_v1_pair_forest_lane_address(&POOL, &master_key, i as u8)
            .unwrap()
            .0
    });
    let (vault_key, vault_bump) = pool_v1_vault_token_account_address(&POOL, &master_key);
    let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);

    // Fresh LiteSVM world: zero pre-seeded pool accounts.
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = STRICT_LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(
        addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        &noop_elf,
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(POOL), &pool_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(VERIFIER), &verifier_elf)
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
    put(&mut s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6))?;
    put(
        &mut s,
        SRC_TOKEN,
        LEGACY_SPL_TOKEN_PROGRAM_ID,
        10_000_000,
        token_acct_data(MINT, dep_auth_pk, 50_000 * UNIT),
    )?;
    put(
        &mut s,
        PAYOUT,
        LEGACY_SPL_TOKEN_PROGRAM_ID,
        10_000_000,
        token_acct_data(MINT, dep_auth_pk, 17 * UNIT),
    )?;
    put(
        &mut s,
        DEST,
        LEGACY_SPL_TOKEN_PROGRAM_ID,
        10_000_000,
        token_acct_data(MINT, dep_auth_pk, 23 * UNIT),
    )?;
    ensure!(s.get_account(&addr(master_key)).is_none());
    ensure!(s.get_account(&addr(vault_key)).is_none());
    for l in lanes {
        ensure!(s.get_account(&addr(l)).is_none());
    }

    // ==================== AS2I: INITIALISE FRESH POOL ====================
    let init = PoolInitializationV1 {
        asset_mint: MINT.to_bytes(),
        token_program: LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
        deployment_domain: DOMAIN,
        asset_id: ASSET_ID,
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
    init_accs.extend([
        meta(MINT, false, false),
        meta(vault_key, false, true),
        meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
        meta(payer_pk, true, true),
        meta(SYSTEM, false, false),
    ]);
    let init_ix = Instruction {
        program_id: addr(POOL),
        accounts: init_accs,
        data: encode_pair_forest_initialize_w24_instruction(&init)
            .map_err(|e| anyhow!("{e:?}"))?
            .to_vec(),
    };
    let (init_cu, init_tx_bytes, _) = send_signed_tx(&mut s, &[init_ix], &[signer()], STRICT_LIMIT)?;
    ensure!(init_cu <= STRICT_LIMIT as u64);
    println!("[chain] AS2I OK: CU={init_cu}/{STRICT_LIMIT}, tx_bytes={init_tx_bytes}");

    let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();
    let mut deposit_helper = |s: &mut LiteSVM,
                              lane_leaves: &mut [Vec<Digest24>; 8],
                              owner: Digest24,
                              lane_id: u8,
                              amount: u32|
     -> Result<(Digest24, Digest24, PairLeafWitness24, u64, u64, usize, Vec<u8>)> {
        let expected_leaf_index = lane_leaves[usize::from(lane_id)].len() as u64;
        let salt = derive_deposit_salt_24(lane_id, expected_leaf_index);
        let cm = note_commitment_24(&owner, amount, ASSET_ID, &salt);
        ensure!(cm[9] != M31::ZERO, "empty-slot sentinel hit on deposit");
        let pair_leaf = PairLeafWitness24::single_output(cm).map_err(|_| anyhow!("pair_leaf"))?;
        let lane_pk = lanes[usize::from(lane_id)];
        let page0 = pool_v1_root_page_address(&POOL, &lane_pk, 0).0;
        let is_genesis = expected_leaf_index == 0;
        let data = encode_pair_forest_deposit_w24_instruction(
            &owner,
            amount,
            lane_id,
            expected_leaf_index,
        )?
        .to_vec();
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
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: accs,
            data: data.clone(),
        };
        s.expire_blockhash();
        let (cu, tx_bytes, _) = send_signed_tx(s, &[ix], &[signer(), &dep_auth], STRICT_LIMIT)?;
        ensure!(cu <= STRICT_LIMIT as u64);
        lane_leaves[usize::from(lane_id)].push(pair_leaf.leaf_digest());
        Ok((salt, cm, pair_leaf, expected_leaf_index, cu, tx_bytes, data))
    };

    // ==================== STEP 1: AS2D v2 DEPOSIT A (Account 1, lane 0, index 0) ====================
    let (salt_a, cm_a, pair_leaf_a, leaf_idx_a, dep_a_cu, dep_a_tx_bytes, dep_a_ix_data) =
        deposit_helper(&mut s, &mut lane_leaves, owner1, 0, DEPOSIT_A_VALUE)?;
    ensure!(leaf_idx_a == 0);
    println!("[chain] Step 1 AS2D deposit A OK: CU={dep_a_cu}/{STRICT_LIMIT}, tx_bytes={dep_a_tx_bytes}");

    // Minimal 1-unit setup deposits into lanes 1..=7 so every lane has root page 0 created by AS2D.
    let mut setup_rng = Rng(LANE_SETUP_RNG_SEED);
    let mut setup_deposit_cus = Vec::new();
    for lane_id in 1..8u8 {
        let setup_nk = setup_rng.digest24();
        let setup_owner = derive_owner_key_24(&setup_nk);
        let (_s, _cm, _pl, idx, cu, _tb, _d) =
            deposit_helper(&mut s, &mut lane_leaves, setup_owner, lane_id, 1)?;
        ensure!(idx == 0);
        setup_deposit_cus.push(json!({ "lane_id": lane_id, "leaf_index": idx, "value": 1, "cu": cu }));
    }
    let vault_after_step1 = token_balance(&s, vault_key);
    ensure!(vault_after_step1 == (u64::from(DEPOSIT_A_VALUE) + 7) * UNIT);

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

    // AS2C checkpoint 0
    let (ckpt0_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 0);
    s.expire_blockhash();
    let (ckpt0_cu, ckpt0_tx_bytes, _) =
        send_signed_tx(&mut s, &[make_ckpt_ix(ckpt0_key)], &[signer()], STRICT_LIMIT)?;
    ensure!(ckpt0_cu <= STRICT_LIMIT as u64);
    let ckpt0_raw = s.get_account(&addr(ckpt0_key)).unwrap().data.clone();
    let ckpt0 = PairForestCheckpoint24::decode(&ckpt0_raw).map_err(|_| anyhow!("ckpt0 decode"))?;
    let ckpt0_lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
        PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data)
            .unwrap()
            .tree
            .root
    });
    ensure!(ckpt0.sequence == 0 && ckpt0.global_root == pair_forest_global_root_24(&ckpt0_lane_roots));

    let step1_master_raw = s.get_account(&addr(master_key)).unwrap().data.clone();
    let step1_lane0_raw = s.get_account(&addr(lanes[0])).unwrap().data.clone();
    let step1_lane0 = PairForestLaneState24::decode(&step1_lane0_raw).map_err(|_| anyhow!("lane0"))?;
    let step1_page0_pk = pool_v1_root_page_address(&POOL, &lanes[0], 0).0;
    let step1_page0_raw = s.get_account(&addr(step1_page0_pk)).unwrap().data.clone();

    let step1_ix_art = write_artefact(out_dir, "step1_deposit_A.ix.bin", &dep_a_ix_data)?;
    let step1_master_art = write_artefact(out_dir, "step1_master.bin", &step1_master_raw)?;
    let step1_lane0_art = write_artefact(out_dir, "step1_lane0.bin", &step1_lane0_raw)?;
    let step1_page0_art = write_artefact(out_dir, "step1_lane0_page0.bin", &step1_page0_raw)?;
    let step1_ckpt0_art = write_artefact(out_dir, "step1_ckpt0.bin", &ckpt0_raw)?;

    let step1_json = json!({
        "step": 1,
        "operation": "AS2D_v2_deposit",
        "note_label": "A",
        "signed_cu_limit": STRICT_LIMIT,
        "as2i_cu": init_cu,
        "as2d_deposit_a_cu": dep_a_cu,
        "as2d_deposit_a_tx_bytes": dep_a_tx_bytes,
        "as2c_checkpoint_0_cu": ckpt0_cu,
        "as2c_checkpoint_0_tx_bytes": ckpt0_tx_bytes,
        "setup_deposits_lanes_1_to_7": setup_deposit_cus,
        "opened_note_A": {
            "account": "account_1",
            "owner_key": digest_json(&owner1),
            "value": DEPOSIT_A_VALUE,
            "asset_id": ASSET_ID.0,
            "salt": digest_json(&salt_a),
            "commitment": digest_json(&cm_a),
            "commitment_limb9_nonzero": cm_a[9] != M31::ZERO,
            "lane_id": 0,
            "leaf_index": leaf_idx_a,
            "selected_second": false,
            "pair_leaf_digest": digest_json(&pair_leaf_a.leaf_digest()),
        },
        "salt_derivation": {
            "formula": "derive_deposit_salt_24(lane_id=0, leaf_index=0)",
            "domain": "DOMAIN_DEPOSIT_SALT = 0x4153_0006",
            "lane_id": 0,
            "leaf_index": 0,
            "deposit_salt": digest_json(&salt_a),
        },
        "settled_state": {
            "master": master_json(master_key, &step1_master_raw)?,
            "lane_0": lane_json(&step1_lane0, lanes[0]),
            "lane_0_page_0_filled": u16::from_le_bytes(step1_page0_raw[56..58].try_into().unwrap()),
            "checkpoint_0": ckpt_json(&ckpt0, ckpt0_key),
            "checkpoint_0_lane_roots": ckpt0_lane_roots.iter().map(digest_json).collect::<Vec<_>>(),
            "token_balances_base_units": {
                "vault": token_balance(&s, vault_key),
                "payout": token_balance(&s, PAYOUT),
                "dest": token_balance(&s, DEST),
                "src": token_balance(&s, SRC_TOKEN),
            },
        },
        "artefacts": {
            "deposit_ix": step1_ix_art,
            "master": step1_master_art,
            "lane_0": step1_lane0_art,
            "lane_0_page_0": step1_page0_art,
            "checkpoint_0": step1_ckpt0_art,
        },
    });
    let step1_json_bytes = serde_json::to_vec_pretty(&step1_json)?;
    fs::write(out_dir.join("step1_deposit_A.json"), [step1_json_bytes.as_slice(), b"\n"].concat())?;

    // ==================== STEP 2: ASQ2 TRANSFER (A -> R + C1, fee 37) ====================
    let mem_sibs_1 = compute_lane_merkle_siblings(&lane_leaves[0], 0, ckpt0_lane_roots[0])?;
    let super_sibs_1 = compute_super_root_siblings(&ckpt0_lane_roots, 0);
    let input_w_1 = PairInputNoteWitness24 {
        nullifier_key: nk1,
        value: DEPOSIT_A_VALUE,
        salt: salt_a,
        pair_leaf: pair_leaf_a,
        selected_second: false,
        membership_siblings: mem_sibs_1,
        membership_index: 0,
        input_lane: 0,
        super_root_siblings: super_sibs_1,
    };
    let nf_state_1 = derive_nullifier_state_24(&nk1, &salt_a);
    let nf_1 = derive_nullifier_24(&nk1, &salt_a);
    let (chg_salt_1, rec_salt_1) = derive_output_salts_24(&nk1, &salt_a);
    let chg_st_1 = derive_salt_state_from_nullifier_state_24(&nf_state_1, DOMAIN_CHANGE_SALT);
    let rec_st_1 = derive_salt_state_from_nullifier_state_24(&nf_state_1, DOMAIN_RECIPIENT_SALT);
    ensure!(chg_salt_1 == extract_packed_salt_24(&chg_st_1));
    ensure!(rec_salt_1 == extract_packed_salt_24(&rec_st_1));
    let raw_cap_1: Digest24 = core::array::from_fn(|i| nf_state_1[14 + i]);
    ensure!(chg_salt_1 != rec_salt_1 && chg_salt_1 != raw_cap_1 && rec_salt_1 != raw_cap_1);
    ensure!(chg_salt_1 != salt_a && rec_salt_1 != salt_a);

    let out_lane_1 = pair_forest_output_lane_24(&nf_1).map_err(|_| anyhow!("out lane 1"))?;
    let out_lane_1_pk = lanes[usize::from(out_lane_1)];
    let (out_page_1_pk, out_page_1_bump) = pool_v1_root_page_address(&POOL, &out_lane_1_pk, 0);
    let nf_1_bytes = encode_digest24_canonical(&nf_1);
    let (marker_1_pk, _) =
        pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_1_bytes)
            .map_err(|e| anyhow!("{e:?}"))?;

    let live_lane_1_before =
        PairForestLaneState24::decode(&s.get_account(&addr(out_lane_1_pk)).unwrap().data)
            .map_err(|_| anyhow!("live lane 1"))?;
    let snap_1 = PairLiveSnapshot24 {
        pool: master_key.to_bytes(),
        deployment_domain: DOMAIN,
        sequence: live_lane_1_before.tree.next_leaf_index,
        next_pair_index: live_lane_1_before.tree.next_leaf_index,
        current_root: live_lane_1_before.tree.root,
        frontier: live_lane_1_before.tree.frontier,
    };

    let chg_value_1 = DEPOSIT_A_VALUE - TRANSFER_RECIPIENT_VALUE - TRANSFER_FEE;
    ensure!(TRANSFER_RECIPIENT_VALUE + chg_value_1 + TRANSFER_FEE == DEPOSIT_A_VALUE);
    let rec_w_1 = OutputNoteWitness24 {
        owner_key: owner2,
        value: TRANSFER_RECIPIENT_VALUE,
    };
    let chg_w_1 = OutputNoteWitness24 {
        owner_key: owner1,
        value: chg_value_1,
    };
    let cm_r = note_commitment_24(&owner2, TRANSFER_RECIPIENT_VALUE, ASSET_ID, &rec_salt_1);
    let cm_c1 = note_commitment_24(&owner1, chg_value_1, ASSET_ID, &chg_salt_1);
    ensure!(cm_r[9] != M31::ZERO && cm_c1[9] != M31::ZERO);
    let pair_leaf_1 = PairLeafWitness24::two_outputs(cm_r, cm_c1).map_err(|_| anyhow!("pair1"))?;
    let (carrier_data_1, delivery_digest_1) = make_carrier_payload(false);
    let pub_t = PrivateTransferPublic24 {
        pool: master_key.to_bytes(),
        deployment_domain: DOMAIN,
        anchor_sequence: 0,
        anchor_root: ckpt0.global_root,
        nullifier: nf_1,
        asset_id: ASSET_ID,
        recipient_commitment: cm_r,
        change_commitment: cm_c1,
        fee_amount: TRANSFER_FEE,
        fee_payout_token_account: PAYOUT.to_bytes(),
        delivery_digest: delivery_digest_1,
    };
    let (trace_1, stmt_1) =
        build_transfer_trace_24(&pub_t, &input_w_1, &rec_w_1, &chg_w_1, snap_1, out_lane_1, 0)
            .map_err(|_| anyhow!("ttrace"))?;

    let (proof_1, joint_ranks_1, attempt_1) = prove_f5w24_fixture_with_ranks(
        &stmt_1,
        &trace_1,
        Variant::S2,
        HOST_HASH,
        &PROVER_RANDOMNESS_SEED,
    )
    .map_err(|e| anyhow!("prove step 2: {e:?}"))?;
    let verify_1 = verify_and_mutate_672(
        "step2_transfer",
        &stmt_1,
        &live_lane_1_before,
        &proof_1,
        &joint_ranks_1,
        attempt_1,
    )?;

    // Stage and execute signed single-transaction transfer in LiteSVM.
    let mut proof_acct_1 = Vec::with_capacity(848 + proof_1.len());
    proof_acct_1.extend_from_slice(&stmt_1.transition.candidate_afterstate.encode());
    proof_acct_1.extend_from_slice(&proof_1);
    put(&mut s, PROOF_KEY, SYSTEM, 500_000_000, proof_acct_1)?;

    let v_b1 = token_balance(&s, vault_key);
    let p_b1 = token_balance(&s, PAYOUT);
    let d_b1 = token_balance(&s, DEST);
    let req_1 = PairForestTerminalRequest24 {
        verifier_profile: PROFILE,
        verifier_release: RELEASE,
        pool: POOL.to_bytes(),
        output_lane: out_lane_1,
        checkpoint_sequence: 0,
        payment: stmt_1.payment,
    };
    let mut ix_data_1 = req_1.encode().map_err(|_| anyhow!("req1 enc"))?.to_vec();
    ix_data_1.extend_from_slice(&[out_page_1_bump, 0u8, vault_auth_bump, vault_bump]);
    let pool_ix_1 = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(master_key, false, false),
            meta(ckpt0_key, false, false),
            meta(out_lane_1_pk, false, true),
            meta(out_page_1_pk, false, true),
            meta(marker_1_pk, false, true),
            meta(payer_pk, true, true),
            meta(SYSTEM, false, false),
            meta(reg_key, false, false),
            meta(ent_key, false, false),
            meta(VERIFIER, false, false),
            meta(PROOF_KEY, false, false),
            meta(MINT, false, false),
            meta(vault_key, false, true),
            meta(auth_key, false, false),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            meta(PAYOUT, false, true),
            meta(VCHECK, false, false),
            meta(solana_program::sysvar::instructions::ID, false, false),
        ],
        data: ix_data_1,
    };
    let carrier_ix_1 = Instruction {
        program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        accounts: vec![meta(payer_pk, true, false)],
        data: carrier_data_1,
    };
    s.expire_blockhash();
    let (tx1_cu, tx1_bytes, ret_1) =
        send_signed_tx(&mut s, &[carrier_ix_1.clone(), pool_ix_1.clone()], &[signer()], STRICT_LIMIT)?;
    ensure!(tx1_cu <= STRICT_LIMIT as u64);

    let pay_1_bytes = stmt_1.payment.encode().map_err(|_| anyhow!("pay1 enc"))?;
    let expected_binding_1 = terminal_result_binding_hash_24(
        sha_slices,
        &PROFILE,
        &RELEASE,
        &POOL.to_bytes(),
        &DOMAIN,
        out_lane_1,
        0,
        live_lane_1_before.tree.next_leaf_index,
        &pay_1_bytes,
    );
    let expected_ret_1 = PairForestTerminalResult24 {
        binding_hash: expected_binding_1,
        afterstate: stmt_1.transition.candidate_afterstate,
    }
    .encode();
    ensure!(ret_1 == expected_ret_1, "step 2 return data mismatch");
    ensure!(
        v_b1 - token_balance(&s, vault_key) == u64::from(TRANSFER_FEE) * UNIT
            && token_balance(&s, PAYOUT) - p_b1 == u64::from(TRANSFER_FEE) * UNIT
            && token_balance(&s, DEST) == d_b1
    );

    let out_lane_1_after_raw = s.get_account(&addr(out_lane_1_pk)).unwrap().data.clone();
    let out_lane_1_after =
        PairForestLaneState24::decode(&out_lane_1_after_raw).map_err(|_| anyhow!("lane1 after"))?;
    let out_pair_idx_1 = live_lane_1_before.tree.next_leaf_index;
    ensure!(
        out_lane_1_after.tree.root == stmt_1.transition.candidate_afterstate.next_root
            && out_lane_1_after.tree.next_leaf_index == out_pair_idx_1 + 1
    );
    let out_page_1_after_raw = s.get_account(&addr(out_page_1_pk)).unwrap().data.clone();
    let filled_1 = u16::from_le_bytes(out_page_1_after_raw[56..58].try_into().unwrap());
    ensure!(filled_1 == (out_pair_idx_1 + 2) as u16);
    let slot_off_1 = ROOT_PAGE_24_HEADER_BYTES + usize::from(filled_1 - 1) * 40;
    ensure!(
        &out_page_1_after_raw[slot_off_1..slot_off_1 + 40]
            == &encode_digest24_canonical(&stmt_1.transition.candidate_afterstate.next_root)
    );
    let marker_1_raw = s.get_account(&addr(marker_1_pk)).unwrap().data.clone();
    ensure!(
        marker_1_raw.len() == NULLIFIER_MARKER_24_BYTES
            && &marker_1_raw[0..8] == NULLIFIER_MARKER_24_MAGIC
            && &marker_1_raw[8..48] == &nf_1_bytes
    );

    // Replay rejection check for Step 2.
    let prot_1 = [master_key, ckpt0_key, out_lane_1_pk, out_page_1_pk, marker_1_pk, vault_key, PAYOUT, DEST];
    let snap1_b: Vec<_> = prot_1.iter().map(|k| s.get_account(&addr(*k))).collect();
    s.expire_blockhash();
    let rep1 = send_signed_tx(&mut s, &[carrier_ix_1, pool_ix_1], &[signer()], STRICT_LIMIT - 1);
    ensure!(rep1.is_err(), "step 2 replay succeeded");
    let rep1_err = format!("{}", rep1.unwrap_err());
    ensure!(rep1_err.contains("InstructionError") && !rep1_err.contains("AlreadyProcessed"));
    let snap1_a: Vec<_> = prot_1.iter().map(|k| s.get_account(&addr(*k))).collect();
    ensure!(snap1_b == snap1_a, "step 2 replay mutated state");

    // Track lane_leaves for the appended transfer pair leaf.
    lane_leaves[usize::from(out_lane_1)].push(pair_leaf_1.leaf_digest());
    ensure!(lane_leaves[usize::from(out_lane_1)].len() as u64 == out_lane_1_after.tree.next_leaf_index);

    // AS2C checkpoint 1
    let (ckpt1_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);
    s.expire_blockhash();
    let (ckpt1_cu, ckpt1_tx_bytes, _) =
        send_signed_tx(&mut s, &[make_ckpt_ix(ckpt1_key)], &[signer()], STRICT_LIMIT)?;
    ensure!(ckpt1_cu <= STRICT_LIMIT as u64);
    let ckpt1_raw = s.get_account(&addr(ckpt1_key)).unwrap().data.clone();
    let ckpt1 = PairForestCheckpoint24::decode(&ckpt1_raw).map_err(|_| anyhow!("ckpt1 decode"))?;
    let ckpt1_lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
        PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data)
            .unwrap()
            .tree
            .root
    });
    ensure!(ckpt1.sequence == 1 && ckpt1.global_root == pair_forest_global_root_24(&ckpt1_lane_roots));
    let step2_master_raw = s.get_account(&addr(master_key)).unwrap().data.clone();

    println!(
        "[chain] Step 2 ASQ2 transfer OK: CU={tx1_cu}/{STRICT_LIMIT}, out_lane={out_lane_1}, out_pair_idx={out_pair_idx_1}, muts=672/672, replay_unchanged=true"
    );

    let stmt_1_public_bytes = stmt_1.encode_public_bytes().map_err(|_| anyhow!("stmt1 enc"))?;
    let afterstate_1_bytes = stmt_1.transition.candidate_afterstate.encode();
    let s2_proof_art = write_artefact(out_dir, "step2_transfer_A_to_R_C1.proof.bin", &proof_1)?;
    let s2_stmt_art = write_artefact(out_dir, "step2_transfer_A_to_R_C1.statement.bin", &stmt_1_public_bytes)?;
    let s2_pay_art = write_artefact(out_dir, "step2_transfer_A_to_R_C1.payment.bin", &pay_1_bytes)?;
    let s2_after_art = write_artefact(out_dir, "step2_transfer_A_to_R_C1.afterstate.bin", &afterstate_1_bytes)?;
    let s2_ret_art = write_artefact(out_dir, "step2_transfer_A_to_R_C1.return_data.bin", &ret_1)?;
    let s2_master_art = write_artefact(out_dir, "step2_master.bin", &step2_master_raw)?;
    let s2_lane_art = write_artefact(out_dir, "step2_out_lane.bin", &out_lane_1_after_raw)?;
    let s2_page_art = write_artefact(out_dir, "step2_out_page0.bin", &out_page_1_after_raw)?;
    let s2_marker_art = write_artefact(out_dir, "step2_marker.bin", &marker_1_raw)?;
    let s2_ckpt1_art = write_artefact(out_dir, "step2_ckpt1.bin", &ckpt1_raw)?;

    let step2_json = json!({
        "step": 2,
        "operation": "ASQ2_PrivateTransfer",
        "signed_cu_limit": STRICT_LIMIT,
        "transaction_cu": tx1_cu,
        "headroom_below_1300000": 1_300_000i64 - tx1_cu as i64,
        "transaction_bytes": tx1_bytes,
        "as2c_checkpoint_1_cu": ckpt1_cu,
        "as2c_checkpoint_1_tx_bytes": ckpt1_tx_bytes,
        "anchor_sequence": 0,
        "anchor_root": digest_json(&ckpt0.global_root),
        "output_lane": out_lane_1,
        "output_pair_index": out_pair_idx_1,
        "fee_amount": TRANSFER_FEE,
        "delivery_digest_hex": hex_of(&delivery_digest_1),
        "nullifier": digest_json(&nf_1),
        "nullifier_final_state_cap_14_24": digest_json(&raw_cap_1),
        "derived_salts": {
            "change_salt": digest_json(&chg_salt_1),
            "recipient_salt": digest_json(&rec_salt_1),
            "distinct_from_each_other": chg_salt_1 != rec_salt_1,
            "distinct_from_input_salt": chg_salt_1 != salt_a && rec_salt_1 != salt_a,
            "distinct_from_raw_capacity": chg_salt_1 != raw_cap_1 && rec_salt_1 != raw_cap_1,
        },
        "opened_input_note_A": {
            "account": "account_1",
            "owner_key": digest_json(&owner1),
            "value": DEPOSIT_A_VALUE,
            "asset_id": ASSET_ID.0,
            "salt": digest_json(&salt_a),
            "commitment": digest_json(&cm_a),
            "input_lane": 0,
            "membership_index": 0,
            "selected_second": false,
        },
        "opened_output_note_R": {
            "account": "account_2",
            "owner_key": digest_json(&owner2),
            "value": TRANSFER_RECIPIENT_VALUE,
            "asset_id": ASSET_ID.0,
            "salt": digest_json(&rec_salt_1),
            "commitment": digest_json(&cm_r),
            "commitment_limb9_nonzero": cm_r[9] != M31::ZERO,
            "slot_in_pair_leaf": 0,
        },
        "opened_output_note_C1": {
            "account": "account_1",
            "owner_key": digest_json(&owner1),
            "value": chg_value_1,
            "asset_id": ASSET_ID.0,
            "salt": digest_json(&chg_salt_1),
            "commitment": digest_json(&cm_c1),
            "commitment_limb9_nonzero": cm_c1[9] != M31::ZERO,
            "slot_in_pair_leaf": 1,
        },
        "output_pair_leaf_digest": digest_json(&pair_leaf_1.leaf_digest()),
        "native_verification": verify_1,
        "replay_rejected": true,
        "replay_state_unchanged": true,
        "settled_state": {
            "master": master_json(master_key, &step2_master_raw)?,
            "output_lane_before": lane_json(&live_lane_1_before, out_lane_1_pk),
            "output_lane_after": lane_json(&out_lane_1_after, out_lane_1_pk),
            "output_page_0_filled": filled_1,
            "marker_address": marker_1_pk.to_string(),
            "marker_bytes": marker_1_raw.len(),
            "marker_sha256": sha_hex(&marker_1_raw),
            "checkpoint_1": ckpt_json(&ckpt1, ckpt1_key),
            "checkpoint_1_lane_roots": ckpt1_lane_roots.iter().map(digest_json).collect::<Vec<_>>(),
            "token_balances_base_units": {
                "vault": token_balance(&s, vault_key),
                "payout": token_balance(&s, PAYOUT),
                "dest": token_balance(&s, DEST),
                "src": token_balance(&s, SRC_TOKEN),
            },
        },
        "artefacts": {
            "proof": s2_proof_art,
            "statement": s2_stmt_art,
            "payment": s2_pay_art,
            "afterstate": s2_after_art,
            "return_data": s2_ret_art,
            "master": s2_master_art,
            "output_lane": s2_lane_art,
            "output_page_0": s2_page_art,
            "marker": s2_marker_art,
            "checkpoint_1": s2_ckpt1_art,
        },
    });
    fs::write(
        out_dir.join("step2_transfer_A_to_R_C1.json"),
        [serde_json::to_vec_pretty(&step2_json)?.as_slice(), b"\n"].concat(),
    )?;

    // ==================== STEP 3: ASQ2 WITHDRAWAL (C1 -> dest 250 + fee 37 + C2 76) ====================
    let mem_sibs_2 = compute_lane_merkle_siblings(
        &lane_leaves[usize::from(out_lane_1)],
        out_pair_idx_1 as usize,
        ckpt1_lane_roots[usize::from(out_lane_1)],
    )?;
    let super_sibs_2 = compute_super_root_siblings(&ckpt1_lane_roots, usize::from(out_lane_1));
    let input_w_2 = PairInputNoteWitness24 {
        nullifier_key: nk1,
        value: chg_value_1,
        salt: chg_salt_1,
        pair_leaf: pair_leaf_1,
        selected_second: true,
        membership_siblings: mem_sibs_2,
        membership_index: out_pair_idx_1 as u32,
        input_lane: out_lane_1,
        super_root_siblings: super_sibs_2,
    };
    let nf_state_2 = derive_nullifier_state_24(&nk1, &chg_salt_1);
    let nf_2 = derive_nullifier_24(&nk1, &chg_salt_1);
    let (chg_salt_2, unused_rec_salt_2) = derive_output_salts_24(&nk1, &chg_salt_1);
    let chg_st_2 = derive_salt_state_from_nullifier_state_24(&nf_state_2, DOMAIN_CHANGE_SALT);
    ensure!(chg_salt_2 == extract_packed_salt_24(&chg_st_2));
    let raw_cap_2: Digest24 = core::array::from_fn(|i| nf_state_2[14 + i]);
    ensure!(nf_2 != nf_1);
    ensure!(chg_salt_2 != raw_cap_2 && chg_salt_2 != salt_a && chg_salt_2 != chg_salt_1 && chg_salt_2 != rec_salt_1);

    let out_lane_2 = pair_forest_output_lane_24(&nf_2).map_err(|_| anyhow!("out lane 2"))?;
    let out_lane_2_pk = lanes[usize::from(out_lane_2)];
    let (out_page_2_pk, out_page_2_bump) = pool_v1_root_page_address(&POOL, &out_lane_2_pk, 0);
    let nf_2_bytes = encode_digest24_canonical(&nf_2);
    let (marker_2_pk, _) =
        pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_2_bytes)
            .map_err(|e| anyhow!("{e:?}"))?;

    let live_lane_2_before =
        PairForestLaneState24::decode(&s.get_account(&addr(out_lane_2_pk)).unwrap().data)
            .map_err(|_| anyhow!("live lane 2"))?;
    let snap_2 = PairLiveSnapshot24 {
        pool: master_key.to_bytes(),
        deployment_domain: DOMAIN,
        sequence: live_lane_2_before.tree.next_leaf_index,
        next_pair_index: live_lane_2_before.tree.next_leaf_index,
        current_root: live_lane_2_before.tree.root,
        frontier: live_lane_2_before.tree.frontier,
    };

    let chg_value_2 = chg_value_1 - WITHDRAW_AMOUNT - WITHDRAW_FEE;
    ensure!(WITHDRAW_AMOUNT + chg_value_2 + WITHDRAW_FEE == chg_value_1);
    let chg_w_2 = OutputNoteWitness24 {
        owner_key: owner1,
        value: chg_value_2,
    };
    let cm_c2 = note_commitment_24(&owner1, chg_value_2, ASSET_ID, &chg_salt_2);
    ensure!(cm_c2[9] != M31::ZERO);
    let pair_leaf_2 = PairLeafWitness24::single_output(cm_c2).map_err(|_| anyhow!("pair2"))?;
    let (carrier_data_2, delivery_digest_2) = make_carrier_payload(true);
    let pub_w = WithdrawalPublic24 {
        pool: master_key.to_bytes(),
        deployment_domain: DOMAIN,
        anchor_sequence: 1,
        anchor_root: ckpt1.global_root,
        nullifier: nf_2,
        asset_id: ASSET_ID,
        amount: WITHDRAW_AMOUNT,
        destination_token_account: DEST.to_bytes(),
        change_commitment: cm_c2,
        fee_amount: WITHDRAW_FEE,
        fee_payout_token_account: PAYOUT.to_bytes(),
        delivery_digest: delivery_digest_2,
    };
    let (trace_2, stmt_2) =
        build_withdrawal_trace_24(&pub_w, &input_w_2, &chg_w_2, snap_2, out_lane_2, 1)
            .map_err(|_| anyhow!("wtrace"))?;

    let (proof_2, joint_ranks_2, attempt_2) = prove_f5w24_fixture_with_ranks(
        &stmt_2,
        &trace_2,
        Variant::S2,
        HOST_HASH,
        &PROVER_RANDOMNESS_SEED,
    )
    .map_err(|e| anyhow!("prove step 3: {e:?}"))?;
    let verify_2 = verify_and_mutate_672(
        "step3_withdrawal",
        &stmt_2,
        &live_lane_2_before,
        &proof_2,
        &joint_ranks_2,
        attempt_2,
    )?;

    // Stage and execute signed single-transaction withdrawal in LiteSVM.
    let mut proof_acct_2 = Vec::with_capacity(848 + proof_2.len());
    proof_acct_2.extend_from_slice(&stmt_2.transition.candidate_afterstate.encode());
    proof_acct_2.extend_from_slice(&proof_2);
    put(&mut s, PROOF_KEY, SYSTEM, 500_000_000, proof_acct_2)?;

    let v_b2 = token_balance(&s, vault_key);
    let p_b2 = token_balance(&s, PAYOUT);
    let d_b2 = token_balance(&s, DEST);
    let req_2 = PairForestTerminalRequest24 {
        verifier_profile: PROFILE,
        verifier_release: RELEASE,
        pool: POOL.to_bytes(),
        output_lane: out_lane_2,
        checkpoint_sequence: 1,
        payment: stmt_2.payment,
    };
    let mut ix_data_2 = req_2.encode().map_err(|_| anyhow!("req2 enc"))?.to_vec();
    ix_data_2.extend_from_slice(&[out_page_2_bump, 0u8, vault_auth_bump, vault_bump]);
    let pool_ix_2 = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(master_key, false, false),
            meta(ckpt1_key, false, false),
            meta(out_lane_2_pk, false, true),
            meta(out_page_2_pk, false, true),
            meta(marker_2_pk, false, true),
            meta(payer_pk, true, true),
            meta(SYSTEM, false, false),
            meta(reg_key, false, false),
            meta(ent_key, false, false),
            meta(VERIFIER, false, false),
            meta(PROOF_KEY, false, false),
            meta(MINT, false, false),
            meta(vault_key, false, true),
            meta(DEST, false, true),
            meta(auth_key, false, false),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
            meta(PAYOUT, false, true),
            meta(VCHECK, false, false),
            meta(solana_program::sysvar::instructions::ID, false, false),
        ],
        data: ix_data_2,
    };
    let carrier_ix_2 = Instruction {
        program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        accounts: vec![meta(payer_pk, true, false)],
        data: carrier_data_2,
    };
    s.expire_blockhash();
    let (tx2_cu, tx2_bytes, ret_2) =
        send_signed_tx(&mut s, &[carrier_ix_2.clone(), pool_ix_2.clone()], &[signer()], STRICT_LIMIT)?;
    ensure!(tx2_cu <= STRICT_LIMIT as u64);

    let pay_2_bytes = stmt_2.payment.encode().map_err(|_| anyhow!("pay2 enc"))?;
    let expected_binding_2 = terminal_result_binding_hash_24(
        sha_slices,
        &PROFILE,
        &RELEASE,
        &POOL.to_bytes(),
        &DOMAIN,
        out_lane_2,
        1,
        live_lane_2_before.tree.next_leaf_index,
        &pay_2_bytes,
    );
    let expected_ret_2 = PairForestTerminalResult24 {
        binding_hash: expected_binding_2,
        afterstate: stmt_2.transition.candidate_afterstate,
    }
    .encode();
    ensure!(ret_2 == expected_ret_2, "step 3 return data mismatch");
    ensure!(
        v_b2 - token_balance(&s, vault_key) == u64::from(WITHDRAW_AMOUNT + WITHDRAW_FEE) * UNIT
            && token_balance(&s, PAYOUT) - p_b2 == u64::from(WITHDRAW_FEE) * UNIT
            && token_balance(&s, DEST) - d_b2 == u64::from(WITHDRAW_AMOUNT) * UNIT
    );

    let out_lane_2_after_raw = s.get_account(&addr(out_lane_2_pk)).unwrap().data.clone();
    let out_lane_2_after =
        PairForestLaneState24::decode(&out_lane_2_after_raw).map_err(|_| anyhow!("lane2 after"))?;
    let out_pair_idx_2 = live_lane_2_before.tree.next_leaf_index;
    ensure!(
        out_lane_2_after.tree.root == stmt_2.transition.candidate_afterstate.next_root
            && out_lane_2_after.tree.next_leaf_index == out_pair_idx_2 + 1
    );
    let out_page_2_after_raw = s.get_account(&addr(out_page_2_pk)).unwrap().data.clone();
    let filled_2 = u16::from_le_bytes(out_page_2_after_raw[56..58].try_into().unwrap());
    ensure!(filled_2 == (out_pair_idx_2 + 2) as u16);
    let slot_off_2 = ROOT_PAGE_24_HEADER_BYTES + usize::from(filled_2 - 1) * 40;
    ensure!(
        &out_page_2_after_raw[slot_off_2..slot_off_2 + 40]
            == &encode_digest24_canonical(&stmt_2.transition.candidate_afterstate.next_root)
    );
    let marker_2_raw = s.get_account(&addr(marker_2_pk)).unwrap().data.clone();
    ensure!(
        marker_2_raw.len() == NULLIFIER_MARKER_24_BYTES
            && &marker_2_raw[0..8] == NULLIFIER_MARKER_24_MAGIC
            && &marker_2_raw[8..48] == &nf_2_bytes
    );

    // Replay rejection check for Step 3.
    let prot_2 = [master_key, ckpt1_key, out_lane_2_pk, out_page_2_pk, marker_2_pk, vault_key, PAYOUT, DEST];
    let snap2_b: Vec<_> = prot_2.iter().map(|k| s.get_account(&addr(*k))).collect();
    s.expire_blockhash();
    let rep2 = send_signed_tx(&mut s, &[carrier_ix_2, pool_ix_2], &[signer()], STRICT_LIMIT - 1);
    ensure!(rep2.is_err(), "step 3 replay succeeded");
    let rep2_err = format!("{}", rep2.unwrap_err());
    ensure!(rep2_err.contains("InstructionError") && !rep2_err.contains("AlreadyProcessed"));
    let snap2_a: Vec<_> = prot_2.iter().map(|k| s.get_account(&addr(*k))).collect();
    ensure!(snap2_b == snap2_a, "step 3 replay mutated state");

    // AS2C checkpoint 2
    let (ckpt2_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 2);
    s.expire_blockhash();
    let (ckpt2_cu, ckpt2_tx_bytes, _) =
        send_signed_tx(&mut s, &[make_ckpt_ix(ckpt2_key)], &[signer()], STRICT_LIMIT)?;
    ensure!(ckpt2_cu <= STRICT_LIMIT as u64);
    let ckpt2_raw = s.get_account(&addr(ckpt2_key)).unwrap().data.clone();
    let ckpt2 = PairForestCheckpoint24::decode(&ckpt2_raw).map_err(|_| anyhow!("ckpt2 decode"))?;
    let ckpt2_lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
        PairForestLaneState24::decode(&s.get_account(&addr(lanes[i])).unwrap().data)
            .unwrap()
            .tree
            .root
    });
    ensure!(ckpt2.sequence == 2 && ckpt2.global_root == pair_forest_global_root_24(&ckpt2_lane_roots));
    let step3_master_raw = s.get_account(&addr(master_key)).unwrap().data.clone();

    println!(
        "[chain] Step 3 ASQ2 withdrawal OK: CU={tx2_cu}/{STRICT_LIMIT}, out_lane={out_lane_2}, out_pair_idx={out_pair_idx_2}, muts=672/672, replay_unchanged=true"
    );

    let stmt_2_public_bytes = stmt_2.encode_public_bytes().map_err(|_| anyhow!("stmt2 enc"))?;
    let afterstate_2_bytes = stmt_2.transition.candidate_afterstate.encode();
    let s3_proof_art = write_artefact(out_dir, "step3_withdrawal_C1_to_C2.proof.bin", &proof_2)?;
    let s3_stmt_art = write_artefact(out_dir, "step3_withdrawal_C1_to_C2.statement.bin", &stmt_2_public_bytes)?;
    let s3_pay_art = write_artefact(out_dir, "step3_withdrawal_C1_to_C2.payment.bin", &pay_2_bytes)?;
    let s3_after_art = write_artefact(out_dir, "step3_withdrawal_C1_to_C2.afterstate.bin", &afterstate_2_bytes)?;
    let s3_ret_art = write_artefact(out_dir, "step3_withdrawal_C1_to_C2.return_data.bin", &ret_2)?;
    let s3_master_art = write_artefact(out_dir, "step3_master.bin", &step3_master_raw)?;
    let s3_lane_art = write_artefact(out_dir, "step3_out_lane.bin", &out_lane_2_after_raw)?;
    let s3_page_art = write_artefact(out_dir, "step3_out_page0.bin", &out_page_2_after_raw)?;
    let s3_marker_art = write_artefact(out_dir, "step3_marker.bin", &marker_2_raw)?;
    let s3_ckpt2_art = write_artefact(out_dir, "step3_ckpt2.bin", &ckpt2_raw)?;

    let step3_json = json!({
        "step": 3,
        "operation": "ASQ2_Withdrawal",
        "signed_cu_limit": STRICT_LIMIT,
        "transaction_cu": tx2_cu,
        "headroom_below_1300000": 1_300_000i64 - tx2_cu as i64,
        "transaction_bytes": tx2_bytes,
        "as2c_checkpoint_2_cu": ckpt2_cu,
        "as2c_checkpoint_2_tx_bytes": ckpt2_tx_bytes,
        "anchor_sequence": 1,
        "anchor_root": digest_json(&ckpt1.global_root),
        "output_lane": out_lane_2,
        "output_pair_index": out_pair_idx_2,
        "withdrawal_amount": WITHDRAW_AMOUNT,
        "fee_amount": WITHDRAW_FEE,
        "delivery_digest_hex": hex_of(&delivery_digest_2),
        "nullifier": digest_json(&nf_2),
        "nullifier_final_state_cap_14_24": digest_json(&raw_cap_2),
        "derived_salts": {
            "change_salt": digest_json(&chg_salt_2),
            "recipient_salt_block32_dummy_on_withdrawal": true,
            "unused_recipient_salt_formula_value": digest_json(&unused_rec_salt_2),
            "distinct_from_prior_active_salts": chg_salt_2 != salt_a && chg_salt_2 != chg_salt_1 && chg_salt_2 != rec_salt_1,
            "distinct_from_raw_capacity": chg_salt_2 != raw_cap_2,
        },
        "opened_input_note_C1": {
            "account": "account_1",
            "owner_key": digest_json(&owner1),
            "value": chg_value_1,
            "asset_id": ASSET_ID.0,
            "salt": digest_json(&chg_salt_1),
            "commitment": digest_json(&cm_c1),
            "input_lane": out_lane_1,
            "membership_index": out_pair_idx_1,
            "selected_second": true,
            "pair_leaf_first_commitment": digest_json(&cm_r),
            "pair_leaf_second_commitment": digest_json(&cm_c1),
        },
        "opened_output_note_C2": {
            "account": "account_1",
            "owner_key": digest_json(&owner1),
            "value": chg_value_2,
            "asset_id": ASSET_ID.0,
            "salt": digest_json(&chg_salt_2),
            "commitment": digest_json(&cm_c2),
            "commitment_limb9_nonzero": cm_c2[9] != M31::ZERO,
            "slot_in_pair_leaf": 0,
        },
        "output_pair_leaf_digest": digest_json(&pair_leaf_2.leaf_digest()),
        "native_verification": verify_2,
        "replay_rejected": true,
        "replay_state_unchanged": true,
        "settled_state": {
            "master": master_json(master_key, &step3_master_raw)?,
            "output_lane_before": lane_json(&live_lane_2_before, out_lane_2_pk),
            "output_lane_after": lane_json(&out_lane_2_after, out_lane_2_pk),
            "output_page_0_filled": filled_2,
            "marker_address": marker_2_pk.to_string(),
            "marker_bytes": marker_2_raw.len(),
            "marker_sha256": sha_hex(&marker_2_raw),
            "checkpoint_2": ckpt_json(&ckpt2, ckpt2_key),
            "checkpoint_2_lane_roots": ckpt2_lane_roots.iter().map(digest_json).collect::<Vec<_>>(),
            "token_balances_base_units": {
                "vault": token_balance(&s, vault_key),
                "payout": token_balance(&s, PAYOUT),
                "dest": token_balance(&s, DEST),
                "src": token_balance(&s, SRC_TOKEN),
            },
        },
        "artefacts": {
            "proof": s3_proof_art,
            "statement": s3_stmt_art,
            "payment": s3_pay_art,
            "afterstate": s3_after_art,
            "return_data": s3_ret_art,
            "master": s3_master_art,
            "output_lane": s3_lane_art,
            "output_page_0": s3_page_art,
            "marker": s3_marker_art,
            "checkpoint_2": s3_ckpt2_art,
        },
    });
    fs::write(
        out_dir.join("step3_withdrawal_C1_to_C2.json"),
        [serde_json::to_vec_pretty(&step3_json)?.as_slice(), b"\n"].concat(),
    )?;

    // Whole-chain summary & cross-step assertions.
    let nf_c2_future = derive_nullifier_24(&nk1, &chg_salt_2);
    ensure!(nf_1 != nf_2 && nf_1 != nf_c2_future && nf_2 != nf_c2_future);
    ensure!(cm_a != cm_r && cm_a != cm_c1 && cm_a != cm_c2 && cm_r != cm_c1 && cm_r != cm_c2 && cm_c1 != cm_c2);
    ensure!(
        TRANSFER_RECIPIENT_VALUE + chg_value_2 + WITHDRAW_AMOUNT + TRANSFER_FEE + WITHDRAW_FEE
            == DEPOSIT_A_VALUE
    );

    let summary = json!({
        "profile": "V2-PIN-4 (Option D1 / B1_packed)",
        "pool_elf_sha256": sha_hex(&pool_elf),
        "verifier_elf_sha256": sha_hex(&verifier_elf),
        "noop_elf_sha256": sha_hex(&noop_elf),
        "profile_binding_hex": hex_of(&PROFILE),
        "release_binding_hex": hex_of(&RELEASE),
        "preseeded_pool_state": false,
        "signed_cu_limit": STRICT_LIMIT,
        "seeds": {
            "account_1_seed_label": std::str::from_utf8(ACCT1_SEED_LABEL).unwrap(),
            "account_1_seed_sha256": hex_of(&acct1_seed),
            "account_2_seed_label": std::str::from_utf8(ACCT2_SEED_LABEL).unwrap(),
            "account_2_seed_sha256": hex_of(&acct2_seed),
            "lane_setup_rng_seed": format!("0x{LANE_SETUP_RNG_SEED:016x}"),
            "depositor_auth_seed_hex": hex_of(&DEP_AUTH_SEED),
            "prover_randomness_seed_hex": hex_of(&PROVER_RANDOMNESS_SEED),
            "identity_key_domain": std::str::from_utf8(IDENTITY_KEY_24_DOMAIN).unwrap(),
        },
        "accounts": {
            "pool_program": POOL.to_string(),
            "master": master_key.to_string(),
            "mint": MINT.to_string(),
            "vault": vault_key.to_string(),
            "payout": PAYOUT.to_string(),
            "dest": DEST.to_string(),
            "src_token": SRC_TOKEN.to_string(),
            "lanes": lanes.iter().map(|k| k.to_string()).collect::<Vec<_>>(),
            "account_1_nullifier_key": digest_json(&nk1),
            "account_1_owner_key": digest_json(&owner1),
            "account_2_nullifier_key": digest_json(&nk2),
            "account_2_owner_key": digest_json(&owner2),
        },
        "chain_checks": {
            "single_key_reused_for_A_C1_C2": true,
            "all_commitments_distinct_and_limb9_nonzero": true,
            "all_active_salts_distinct": true,
            "nullifiers_pairwise_distinct": true,
            "transfer_and_withdrawal_both_settled_in_same_pool": true,
            "step2_spend_selected_second": false,
            "step3_spend_selected_second": true,
            "value_conservation": {
                "deposit_A": DEPOSIT_A_VALUE,
                "transfer_R": TRANSFER_RECIPIENT_VALUE,
                "transfer_C1": chg_value_1,
                "transfer_fee": TRANSFER_FEE,
                "withdrawal_amount": WITHDRAW_AMOUNT,
                "withdrawal_C2": chg_value_2,
                "withdrawal_fee": WITHDRAW_FEE,
                "check_sum_equals_A": true,
            },
        },
        "cu_summary": {
            "AS2I": init_cu,
            "AS2D_deposit_A": dep_a_cu,
            "AS2C_0": ckpt0_cu,
            "ASQ2_transfer": tx1_cu,
            "AS2C_1": ckpt1_cu,
            "ASQ2_withdrawal": tx2_cu,
            "AS2C_2": ckpt2_cu,
            "peak_asq2": tx1_cu.max(tx2_cu),
            "headroom_below_1300000": 1_300_000i64 - tx1_cu.max(tx2_cu) as i64,
        },
        "proof_digests": {
            "step2_transfer": s2_proof_art,
            "step3_withdrawal": s3_proof_art,
        },
    });
    fs::write(
        out_dir.join("chain_summary.json"),
        [serde_json::to_vec_pretty(&summary)?.as_slice(), b"\n"].concat(),
    )?;

    println!("CHAIN FIXTURES COMPLETE: AS2I={init_cu}, AS2D(A)={dep_a_cu}, ASQ2(transfer)={tx1_cu}, ASQ2(withdrawal)={tx2_cu}");
    Ok(())
}
