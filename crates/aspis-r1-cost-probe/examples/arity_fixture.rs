//! Complete host-native verification, SHA-256 syscall/byte accounting, Merkle
//! structure/ordering/capacity tests, rank guard audits, and extended mutation
//! rejection suite for Aspis V2 arity and sumcheck-trim variants.
//!
//! Usage: arity_fixture <withdrawal|transfer>

use aspis_core::digest::LegacyHashFn;
use aspis_core::field::quintic::{circle_point_from_param_f, Quintic as F};
use aspis_core::field::{M31, P};
use aspis_core::Digest32;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{
    row_shape_f5, slot_offset, COLS, F_BYTES, OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT,
    OFF_GEOMETRY, OFF_INACTIVE, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1, OFF_SEMANTIC,
    OFF_Y1, PROOF_BYTES, QUERIES, ROUND_BYTES, ROW28_RECORD_BYTES, SEMANTIC_PREFIX_BYTES,
    SLOT_NODES, TREE_ARITY, TREE_LEVELS,
};
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;
use aspis_r1_cost_probe::f5w24_rank::{
    check_proof_guard_f5, fold_f5, ranks_single_f5, round_ranks_f5, trace_guard_w24,
};
use aspis_r1_cost_probe::f5w24_verify::PreparedF5W24;
use aspis_r1_cost_probe::f5w24_weights::PointWeightsF5W24;
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_copy::ACTIVE_ROW_MASKS_24;
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, OutputNoteWitness24, PairInputNoteWitness24, PairLeafWitness24,
    PairLiveSnapshot24, PaymentPublic24, PrivateTransferPublic24, WithdrawalPublic24,
};
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_auth_key_24, split_owner, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use sha2::{Digest as _, Sha256};
use std::cell::Cell;

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn m31(&mut self) -> M31 {
        M31(((self.u64() >> 33) as u32) % P)
    }
    fn f(&mut self) -> F {
        F(core::array::from_fn(|_| self.m31().0))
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
            if first.len() == 2 && first[0] == 0x52 && first[1] == TREE_ARITY as u8 {
                self.merkle_parent_calls.set(self.merkle_parent_calls.get() + 1);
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

fn sha_hex(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// Exact sibling count and parent SHA-256 call count for strictly increasing leaf indices.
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

/// Bit-reverse `x` in `bits` bits to construct worst-case maximally separated query sets.
fn bitrev(mut x: u32, bits: u32) -> u32 {
    let mut y = 0u32;
    for _ in 0..bits {
        y = (y << 1) | (x & 1);
        x >>= 1;
    }
    y
}

/// Direct structural, capacity-attainment, ordering, and trailing-zero checks on `verify_parents_f5`.
fn check_merkle_structure_and_capacity() {
    let hash = LegacyHashFn(HOST_HASH);
    let prefix: [u8; 2] = [0x52, TREE_ARITY as u8];

    // 1. Verify worst-case sibling counts attain exact SLOT_NODES capacities.
    let mut wc_full: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, 24)).collect();
    wc_full.sort_unstable();
    let (sib_full, par_full) = multiproof_counts(&wc_full);
    assert_eq!(sib_full, SLOT_NODES[0], "C1/C2 worst-case mismatch");
    assert_eq!(sib_full, SLOT_NODES[1]);

    let mut wc_fold: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, 22)).collect();
    wc_fold.sort_unstable();
    let (sib_fold, par_fold) = multiproof_counts(&wc_fold);
    assert_eq!(sib_fold, SLOT_NODES[2], "folded worst-case mismatch");

    // 2. Build a synthetic sparse tree & multiproof for both worst-case (0 trailing) and
    //    clustered (nonzero trailing capacity) index sets and verify strict acceptance/rejection.
    let build_synthetic = |indices: &[u32], cap: usize| -> ([u8; 32], [[u8; 32]; QUERIES], Vec<u8>, usize) {
        let mut leaves = [[0u8; 32]; QUERIES];
        for (i, &idx) in indices.iter().enumerate() {
            leaves[i] = hash.digest(&[b"SYN-LEAF", &idx.to_le_bytes()]);
        }
        let mut cur_ix: Vec<u32> = indices.to_vec();
        let mut cur_val: Vec<[u8; 32]> = leaves[..indices.len()].to_vec();
        let mut nodes = Vec::with_capacity(cap * 32);
        let arity = TREE_ARITY as u32;
        for depth in 0..TREE_LEVELS {
            let mut next_ix = Vec::new();
            let mut next_val = Vec::new();
            let mut i = 0;
            while i < cur_ix.len() {
                let p = cur_ix[i] / arity;
                let base = p * arity;
                let mut child_hashes: Vec<[u8; 32]> = Vec::with_capacity(TREE_ARITY);
                for slot in 0..arity {
                    let child = base + slot;
                    if i < cur_ix.len() && cur_ix[i] == child {
                        child_hashes.push(cur_val[i]);
                        i += 1;
                    } else {
                        let s = hash.digest(&[b"SYN-SIB", &(depth as u32).to_le_bytes(), &child.to_le_bytes()]);
                        nodes.extend_from_slice(&s);
                        child_hashes.push(s);
                    }
                }
                let mut slices: Vec<&[u8]> = Vec::with_capacity(1 + TREE_ARITY);
                slices.push(&prefix);
                for ch in &child_hashes {
                    slices.push(ch);
                }
                next_ix.push(p);
                next_val.push(hash.digest(&slices));
            }
            cur_ix = next_ix;
            cur_val = next_val;
        }
        assert_eq!(cur_ix.len(), 1);
        assert_eq!(cur_ix[0], 0);
        let used = nodes.len();
        assert!(used <= cap * 32);
        nodes.resize(cap * 32, 0u8);
        (cur_val[0], leaves, nodes, used)
    };

    // Case A: worst-case full slot (exact capacity, 0 trailing bytes).
    let (root_wc, leaves_wc, nodes_wc, used_wc) = build_synthetic(&wc_full, SLOT_NODES[0]);
    assert_eq!(used_wc, SLOT_NODES[0] * 32);
    let mut ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut val = leaves_wc;
    f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut ix, &mut val, QUERIES, &nodes_wc)
        .expect("worst-case verify_parents_f5 failed");

    // Reject swapped leaf order (unsorted indices).
    let mut bad_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut bad_val = leaves_wc;
    bad_ix.swap(0, 1);
    bad_val.swap(0, 1);
    assert!(f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut bad_ix, &mut bad_val, QUERIES, &nodes_wc).is_err());

    // Reject duplicate leaf index.
    let mut dup_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut dup_val = leaves_wc;
    dup_ix[1] = dup_ix[0];
    dup_val[1] = dup_val[0];
    assert!(f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut dup_ix, &mut dup_val, QUERIES, &nodes_wc).is_err());

    // Reject out-of-domain leaf index (>= 2^24).
    let mut oob_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut oob_val = leaves_wc;
    oob_ix[QUERIES - 1] = 1u32 << 24;
    assert!(f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut oob_ix, &mut oob_val, QUERIES, &nodes_wc).is_err());

    // Reject empty n == 0.
    let mut z_ix = [0u32; QUERIES];
    let mut z_val = [[0u8; 32]; QUERIES];
    assert!(f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut z_ix, &mut z_val, 0, &nodes_wc).is_err());

    // Reject truncated sibling buffer.
    let mut t_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut t_val = leaves_wc;
    assert!(f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut t_ix, &mut t_val, QUERIES, &nodes_wc[..used_wc - 32]).is_err());

    // Reject swapped adjacent siblings.
    let mut sw_nodes = nodes_wc.clone();
    let first = sw_nodes[0..32].to_vec();
    let second = sw_nodes[32..64].to_vec();
    sw_nodes[0..32].copy_from_slice(&second);
    sw_nodes[32..64].copy_from_slice(&first);
    let mut s_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut s_val = leaves_wc;
    assert!(f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut s_ix, &mut s_val, QUERIES, &sw_nodes).is_err());

    // Case B: clustered queries (tests multi-child parent aggregation AND strict trailing-zero check).
    let clustered: Vec<u32> = (0..QUERIES as u32).collect();
    let (root_cl, leaves_cl, nodes_cl, used_cl) = build_synthetic(&clustered, SLOT_NODES[0]);
    assert!(used_cl < SLOT_NODES[0] * 32);
    let mut c_ix: [u32; QUERIES] = clustered.clone().try_into().unwrap();
    let mut c_val = leaves_cl;
    f5w24_one_tx::verify_parents_f5(hash, &root_cl, &mut c_ix, &mut c_val, QUERIES, &nodes_cl)
        .expect("clustered multi-child verify_parents_f5 failed");

    // Reject any non-zero byte in unused tail (first byte and last byte).
    for &tail_off in &[used_cl, SLOT_NODES[0] * 32 - 1] {
        let mut nz = nodes_cl.clone();
        nz[tail_off] = 1;
        let mut n_ix: [u32; QUERIES] = clustered.clone().try_into().unwrap();
        let mut n_val = leaves_cl;
        assert!(
            f5w24_one_tx::verify_parents_f5(hash, &root_cl, &mut n_ix, &mut n_val, QUERIES, &nz).is_err(),
            "trailing non-zero byte at {tail_off} not rejected"
        );
    }

    println!(
        "Merkle structure & capacity check (arity={TREE_ARITY}, levels={TREE_LEVELS}): passed | wc_full_sibs={sib_full} ({par_full} parents) | wc_fold_sibs={sib_fold} ({par_fold} parents)"
    );
}

fn check_point_weights_f5h(rng: &mut Rng) {
    for trial in 0..8 {
        let alpha: [F; 10] = core::array::from_fn(|_| rng.f());
        let z0 = circle_point_from_param_f(rng.f()).unwrap();
        let z1 = circle_point_from_param_f(rng.f()).unwrap();
        let z2 = circle_point_from_param_f(rng.f()).unwrap();
        let w = PointWeightsF5W24::new(alpha, &[z0, z1, z2]).unwrap();
        for j in 0..1024 {
            let r = Variant::S2.row(j);
            let inactive = ((ACTIVE_ROW_MASKS_24[r >> 4] >> (r & 15)) & 1) == 0;
            let expected = if inactive { F::ONE } else { F::ZERO };
            assert_eq!(w.raw(0, j), expected, "raw(0, {j}) mismatch on trial {trial}");
        }
        let kappa = rng.f();
        let a0 = rng.f();
        let a1 = rng.f();
        let mat = w.materialize(kappa);
        let w1 = fold_f5(&mat, a0, true);
        let w2 = fold_f5(&w1, a1, true);
        let r: [F; 6] = core::array::from_fn(|_| rng.f());
        let mut eq = [F::ONE; 64];
        let mut n = 1usize;
        let mut digits = [[F::ZERO; 4]; 3];
        for q in 0..3 {
            let x = r[2 * q];
            let y = r[2 * q + 1];
            let xy = x.mul(y);
            digits[q] = [F::ONE.sub(x).sub(y).add(xy), x.sub(xy), y.sub(xy), xy];
        }
        for bit in 0..6 {
            let x = r[bit];
            let omx = F::ONE.sub(x);
            for i in (0..n).rev() {
                let v = eq[i];
                eq[i + n] = v.mul(x);
                eq[i] = v.mul(omx);
            }
            n *= 2;
        }
        let mut direct = F::ZERO;
        for j in 0..64 {
            direct = direct.add(w2[j].mul(eq[j]));
        }
        let fast = w.at_table([a0, a1], kappa, r, &eq, &digits);
        assert_eq!(fast, direct, "PointWeightsF5W24(3-OOD)::at_table mismatch on trial {trial}");
    }
    println!("PointWeightsF5W24(3-OOD) differential check (8 trials): passed");
}

fn flip_limb(proof: &mut [u8], f_offset: usize, limb: usize) {
    let o = f_offset + 4 * limb;
    let v = u32::from_le_bytes(proof[o..o + 4].try_into().unwrap());
    let nv = if v + 1 < P { v + 1 } else { 0 };
    proof[o..o + 4].copy_from_slice(&nv.to_le_bytes());
}

fn main() {
    let kind = std::env::args().nth(1).unwrap_or_else(|| "withdrawal".to_string());
    let mut rng = Rng(0x24f5_2026_1213_0002);
    check_point_weights_f5h(&mut rng);
    check_merkle_structure_and_capacity();

    let pool = [0x41u8; 32];
    let domain = [0x55u8; 32];
    let asset_id = M31(77);
    let nk = rng.digest24();
    let owner = split_owner(&derive_auth_key_24(&nk), &nk);
    let in_salt = rng.digest24();
    let in_val = 1000u32;
    let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
    let pair_leaf = PairLeafWitness24::single_output(in_cm).unwrap();
    let leaf_digest = pair_leaf.leaf_digest();

    let (lane_tree, _) = IncrementalMerkleTree24::empty().append_one(leaf_digest).unwrap();
    let input_lane = 3u8;
    let mut lane_roots = [PAIR_EMPTY_ROOTS_24[20]; 8];
    lane_roots[usize::from(input_lane)] = lane_tree.root;
    let global_root = pair_forest_global_root_24(&lane_roots);
    let h01 = merkle_node_compress_24(&lane_roots[0], &lane_roots[1]);
    let h45 = merkle_node_compress_24(&lane_roots[4], &lane_roots[5]);
    let h67 = merkle_node_compress_24(&lane_roots[6], &lane_roots[7]);
    let super_sibs = [lane_roots[2], h01, merkle_node_compress_24(&h45, &h67)];
    let mem_sibs: [Digest24; 20] = core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]);

    let input_w = PairInputNoteWitness24 {
        auth_secret: nk,
        nullifier_key: nk,
        value: in_val,
        salt: in_salt,
        pair_leaf,
        selected_second: false,
        membership_siblings: mem_sibs,
        membership_index: 0,
        input_lane,
        super_root_siblings: super_sibs,
    };
    let nullifier = derive_nullifier_24(&nk, &in_salt);

    let mut live_tree = IncrementalMerkleTree24::empty();
    for _ in 0..5 {
        let d = rng.digest24();
        live_tree = live_tree.append_one(d).unwrap().0;
    }
    let snapshot = PairLiveSnapshot24 {
        pool,
        deployment_domain: domain,
        sequence: live_tree.next_leaf_index,
        next_pair_index: live_tree.next_leaf_index,
        current_root: live_tree.root,
        frontier: live_tree.frontier,
    };

    let (trace, stmt) = if kind == "transfer" {
        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600, salt: rng.digest24() };
        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 363, salt: rng.digest24() };
        let pub_t = PrivateTransferPublic24 { expiry_slot: u32::MAX,
            pool,
            deployment_domain: domain,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &rec_w.salt),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: 37,
            fee_payout_token_account: [0x99; 32],
            delivery_digest: [0xaa; 32],
        };
        build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, 2, 1).unwrap()
    } else {
        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 263, salt: rng.digest24() };
        let pub_w = WithdrawalPublic24 { expiry_slot: u32::MAX,
            pool,
            deployment_domain: domain,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            amount: 700,
            destination_token_account: [0x88; 32],
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: 37,
            fee_payout_token_account: [0x99; 32],
            delivery_digest: [0xbb; 32],
        };
        build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, 2, 1).unwrap()
    };

    let hash = LegacyHashFn(HOST_HASH);
    let (proof, joint_ranks, attempt) =
        prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])
            .expect("prove_f5w24_fixture_with_ranks failed");
    assert_eq!(proof.len(), PROOF_BYTES);

    // Measure exact SHA-256 call count and total bytes hashed during verification.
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
    f5w24_one_tx::verify_unobserved(&stmt, &proof, c_hash).expect("verify_unobserved failed");

    let (guard_joint, guard_base) = check_proof_guard_f5(&stmt, &proof, hash).expect("check_proof_guard_f5 failed");
    assert_eq!(guard_joint, joint_ranks);
    assert!(guard_base.iter().all(|&r| r == 103), "trace_guard_w24 rank drop: {:?}", guard_base);

    let mut g = [F::ZERO; COLS];
    let prep = PreparedF5W24::from_proof(&stmt, &proof, hash, &mut g).unwrap();
    assert_ne!(prep.z[0], prep.z[1]);
    assert_ne!(prep.z[0], prep.z[2]);
    assert_ne!(prep.z[1], prep.z[2]);
    let rr = round_ranks_f5(&prep.point_alpha);
    assert_eq!(rr, [271, 1, 271]);
    let w = PointWeightsF5W24::new(*prep.point_alpha, &prep.z).unwrap();
    let wmat = w.materialize(prep.kappa);
    let (rd, rh) = ranks_single_f5(&w, &wmat, prep.alpha, &prep.queries);
    let (base_ranks, base_full) = trace_guard_w24(&w, &prep.queries, 3).expect("trace_guard_w24 failed");
    assert_eq!(base_ranks, guard_base);
    assert_eq!(base_full, 103);

    // Compute exact used siblings per tree on this fixture.
    let mut c_idx: Vec<u32> = prep.queries.to_vec();
    c_idx.sort_unstable();
    c_idx.dedup();
    let mut f_idx: Vec<u32> = prep.queries.iter().map(|&u| u / 4).collect();
    f_idx.sort_unstable();
    f_idx.dedup();
    let (used_c, par_c) = multiproof_counts(&c_idx);
    let (used_f, par_f) = multiproof_counts(&f_idx);
    assert_eq!(sha_parents.get(), 2 * par_c + par_f);

    // Check every row-28, row-29, and y2 OOD evaluation lies outside M31
    let r28_off = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES + 5;
    let r29_off = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES + ROW28_RECORD_BYTES + 5;
    let mut r28_non_m = 0usize;
    let mut r29_non_m = 0usize;
    let mut y2_non_m = 0usize;
    for c in 0..COLS {
        let a = F::from_le_bytes(&proof[r28_off + c * F_BYTES..r28_off + (c + 1) * F_BYTES]).unwrap();
        if (a.0[1] | a.0[2] | a.0[3] | a.0[4]) != 0 { r28_non_m += 1; }
        let b = F::from_le_bytes(&proof[r29_off + c * F_BYTES..r29_off + (c + 1) * F_BYTES]).unwrap();
        if (b.0[1] | b.0[2] | b.0[3] | b.0[4]) != 0 { r29_non_m += 1; }
        let d = F::from_le_bytes(&proof[OFF_Y1 + c * F_BYTES..OFF_Y1 + (c + 1) * F_BYTES]).unwrap();
        if (d.0[1] | d.0[2] | d.0[3] | d.0[4]) != 0 { y2_non_m += 1; }
    }
    assert_eq!(r28_non_m, COLS);
    assert_eq!(r29_non_m, COLS);
    assert_eq!(y2_non_m, COLS);

    // Extended mutation rejection suite (covers row27/28/29/y2, omitted-coefficient
    // semantic & fold rounds, Merkle siblings, sibling ordering, trailing zeroes,
    // non-canonical limbs, structure, and statement).
    let mut tested = 0usize;
    let mut rejected = 0usize;
    let mut check_rej = |mut_proof: &[u8], mut_stmt: &aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24, desc: &str| {
        tested += 1;
        if f5w24_one_tx::verify_unobserved(mut_stmt, mut_proof, hash).is_err() {
            rejected += 1;
        } else {
            panic!("mutation NOT rejected: {desc}");
        }
    };

    // 1. All 4*COLS = 120 row-27 claims (low & high limb = 240)
    let r27_off = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES - 4 * COLS * F_BYTES;
    for idx in 0..(4 * COLS) {
        for limb in [0usize, 4usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, r27_off + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("row27[{idx}].limb[{limb}]"));
        }
    }
    // 2. All COLS = 30 row-28, row-29, y2 OOD endpoints (180)
    for idx in 0..COLS {
        for limb in [0usize, 4usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, r28_off + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("row28[{idx}].limb[{limb}]"));
            let mut m = proof.clone();
            flip_limb(&mut m, r29_off + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("row29[{idx}].limb[{limb}]"));
            let mut m = proof.clone();
            flip_limb(&mut m, OFF_Y1 + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("y2[{idx}].limb[{limb}]"));
        }
    }
    // 3. Semantic sumcheck rounds (all 10 rounds: first coeff c0, second transmitted coeff, and last coeff c27 = 60)
    let sem_round_bytes = row_shape_f5(17).unwrap().1;
    let sem_round_coeffs = sem_round_bytes / F_BYTES;
    let rounds_off = OFF_SEMANTIC + 32 + 17 * 5 + 32 + 20;
    for r in 0..10 {
        let base = rounds_off + r * (5 + sem_round_bytes) + 5;
        for &c_idx in &[0usize, 1usize, sem_round_coeffs - 1] {
            for limb in [0usize, 4usize] {
                let mut m = proof.clone();
                flip_limb(&mut m, base + c_idx * F_BYTES, limb);
                check_rej(&m, &stmt, &format!("sem_round[{r}].coeff[{c_idx}].limb[{limb}]"));
            }
        }
    }
    // 4. Opening fold relation rounds round0 and round1 (first, middle, last coeff = 24)
    let fold_coeffs = ROUND_BYTES / F_BYTES;
    for (name, base) in [("round0", OFF_ROUND0), ("round1", OFF_ROUND1)] {
        for &c_idx in &[0usize, fold_coeffs / 2, fold_coeffs - 1] {
            for limb in [0usize, 4usize] {
                let mut m = proof.clone();
                flip_limb(&mut m, base + c_idx * F_BYTES, limb);
                check_rej(&m, &stmt, &format!("{name}.coeff[{c_idx}].limb[{limb}]"));
            }
        }
    }
    // 5. Final 6 quadratic sumcheck rounds (c0 and c2 = 12)
    for b in 0..6 {
        for &c_idx in &[0usize, 1usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, OFF_CERTIFICATE + 40 * b + 20 * c_idx, 0);
            check_rej(&m, &stmt, &format!("cert[{b}].c{c_idx}"));
        }
    }
    // 6. Merkle multiproof mutations across all 3 trees: first/last used sibling flip, adjacent sibling swap, trailing non-zero bytes
    let tree_used = [used_c, used_c, used_f];
    for tree in 0..3 {
        let base = slot_offset(tree);
        let cap = SLOT_NODES[tree];
        let used = tree_used[tree];
        // First used sibling bit flip
        let mut m = proof.clone();
        m[base] ^= 1;
        check_rej(&m, &stmt, &format!("merkle[{tree}].first_sib"));
        // Last used sibling bit flip
        let mut m = proof.clone();
        m[base + (used - 1) * 32 + 31] ^= 1;
        check_rej(&m, &stmt, &format!("merkle[{tree}].last_used_sib"));
        // Swap two adjacent used siblings (canonical sibling ordering check)
        if used >= 2 {
            let mut m = proof.clone();
            let a = m[base..base + 32].to_vec();
            let b = m[base + 32..base + 64].to_vec();
            m[base..base + 32].copy_from_slice(&b);
            m[base + 32..base + 64].copy_from_slice(&a);
            check_rej(&m, &stmt, &format!("merkle[{tree}].swap_sib_0_1"));
        }
        // Inject non-zero byte into unused trailing-zero region (first and last tail byte)
        if used < cap {
            for &tail_off in &[base + used * 32, base + cap * 32 - 1] {
                let mut m = proof.clone();
                m[tail_off] = 1;
                check_rej(&m, &stmt, &format!("merkle[{tree}].trailing_nonzero[{tail_off}]"));
            }
        }
    }
    // 7. Structural byte flips across header, roots, inactive, final, openings (C1, C2 H1/H2, salts, folded), geometry
    let offsets = [
        0usize, 7, 8, OFF_SEMANTIC, OFF_SEMANTIC + 57, OFF_INACTIVE,
        OFF_FOLDED_ROOT, OFF_FINAL, OFF_OPENINGS, OFF_OPENINGS + 512,
        OFF_OPENINGS + 532, OFF_OPENINGS + 672, OFF_OPENINGS + 704,
        OFF_OPENINGS + 736, OFF_OPENINGS + 816, OFF_GEOMETRY,
    ];
    for &off in &offsets {
        let mut m = proof.clone();
        m[off] ^= 1;
        check_rej(&m, &stmt, &format!("byte[{off}]"));
    }
    // 8. Non-canonical >= p limb injections (sem_round[0], round0, round1, row29, y2, C2 H2)
    for &off in &[rounds_off + 5, OFF_ROUND0, OFF_ROUND1, r29_off, OFF_Y1, OFF_OPENINGS + 532] {
        let mut m = proof.clone();
        m[off..off + 4].copy_from_slice(&P.to_le_bytes());
        check_rej(&m, &stmt, &format!("noncanon[{off}]"));
    }
    // 9. Truncation and extension
    check_rej(&proof[..PROOF_BYTES - 1], &stmt, "truncated");
    let mut ext = proof.clone();
    ext.push(0);
    check_rej(&ext, &stmt, "extended");
    // 10. Statement mutation (fee 37 -> 0)
    let mut bad_stmt = stmt;
    match &mut bad_stmt.payment {
        PaymentPublic24::PrivateTransfer(p) => { p.fee_amount = 0; p.fee_payout_token_account = [0; 32]; }
        PaymentPublic24::Withdrawal(p) => { p.fee_amount = 0; p.fee_payout_token_account = [0; 32]; }
    }
    check_rej(&proof, &bad_stmt, "fee_37_to_0");

    let transcript_calls = sha_calls.get() - sha_parents.get() - sha_leaves.get();
    println!(
        "arity_fixture({kind}): OK | arity={TREE_ARITY} | sem_coeffs={sem_round_coeffs} | fold_coeffs={fold_coeffs} | proof_bytes={} | attempt={} | round_ranks={:?} | joint_ranks={:?} | D={:?} | H={:?} | base_trace_guard=27x{} | ood_non_m=({},{},{})/{} | used_sibs=[{},{},{}]/{:?} | sha_calls={} (transcript={}, leaves={}, parents={}) | sha_bytes={} | mutations={}/{} | sha256={}",
        proof.len(), attempt, rr, joint_ranks, rd, rh, base_full,
        r28_non_m, r29_non_m, y2_non_m, COLS,
        used_c, used_c, used_f, SLOT_NODES,
        sha_calls.get(), transcript_calls, sha_leaves.get(), sha_parents.get(),
        sha_bytes.get(), rejected, tested, sha_hex(&proof)
    );
}
