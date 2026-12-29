//! Complete host-native differential, Merkle single/pair structure & duplicate-leaf,
//! OOD/queries failure-branch, CanonicalPublicSlices, rank guard, SHA-256 accounting,
//! and extended mutation rejection suite for the Aspis V2 design of record
//! (N = 2^21 leaves, q = 21 queries, binary trees, hybrid G-aff, simultaneous 3-pt OOD).
//!
//! Covers all REVIEW-BINCU.md §5 items 3 (native), 4, 5, 6, and 7 on top of the
//! 561 mutations of bincu_fixture.rs.
//!
//! Usage: v2_record_fixture <withdrawal|transfer>

use aspis_core::digest::LegacyHashFn;
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{circle_point_from_param_f, Quintic as F};
use aspis_core::field::{M31, P};
use aspis_core::Digest32;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{
    row_shape_f5, slot_offset, C1_LEAF_BYTES, C2_LEAF_BYTES, COLS, F_BYTES, G_BYTES,
    OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_INACTIVE, OFF_OOD, OFF_OPENINGS,
    OFF_ROUND0, OFF_ROUND1, OFF_SEMANTIC, OPENING_BYTES, PROOF_BYTES, QUERIES, ROUND_BYTES,
    SEMANTIC_PREFIX_BYTES, SLOT_NODES, TREE_ARITY, TREE_LEVELS,
};
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_ranks;
use aspis_r1_cost_probe::f5w24_rank::{
    check_proof_guard_f5, fold_f_to_g_dual, fold_g, round_ranks_f5, trace_guard_w24,
};
use aspis_r1_cost_probe::f5w24_verify::{
    sample_ood_f_simul, CanonicalPublicSlices, PreparedF5W24, TranscriptF5, OOD_MAX_ATTEMPTS,
};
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
use std::cell::{Cell, RefCell};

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
    fn g(&mut self) -> G {
        G::new(self.f(), self.f())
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

fn bitrev(mut x: u32, bits: u32) -> u32 {
    let mut y = 0u32;
    for _ in 0..bits {
        y = (y << 1) | (x & 1);
        x >>= 1;
    }
    y
}

fn check_decic_arithmetic(rng: &mut Rng) {
    assert_eq!(G::ZERO.try_inv(), None);
    assert_eq!(G::ONE.try_inv(), Some(G::ONE));
    assert_eq!(G::Y.mul(G::Y), G::ONE.neg());
    for _ in 0..2000 {
        let a = rng.g();
        let b = rng.g();
        let c = rng.g();
        let ref_mul = G::new(
            a.lo.mul(b.lo).sub(a.hi.mul(b.hi)),
            a.lo.mul(b.hi).add(a.hi.mul(b.lo)),
        );
        assert_eq!(a.mul(b), ref_mul);
        assert_eq!(a.mul_add(b, c), ref_mul.add(c));
        assert_eq!(a.square(), a.mul(a));
        let f = rng.f();
        assert_eq!(a.mul_f(f), a.mul(G::from_f(f)));
        assert_eq!(a.mul_f_add(f, c), a.mul(G::from_f(f)).add(c));
        if a != G::ZERO {
            let inv = a.try_inv().unwrap();
            assert_eq!(a.mul(inv), G::ONE);
        }
    }
    let max_f = F([P - 1; 5]);
    let max_g = G::new(max_f, max_f);
    let ref_sq = G::new(
        max_f.mul(max_f).sub(max_f.mul(max_f)),
        max_f.mul(max_f).double(),
    );
    assert_eq!(max_g.mul(max_g), ref_sq);
    assert_eq!(max_g.square(), ref_sq);
    assert_eq!(max_g.mul_add(max_g, max_g), ref_sq.add(max_g));
    println!("Decic G arithmetic & inverse differential check (2,000 + extremal): passed");
}

/// REVIEW-BINCU.md §5 item 6: deterministic mock-hash tests of `sample_ood_f_simul`
/// and `opt6` inlined `TranscriptF5::queries` error & retry branches.
fn check_ood_and_queries_edge_paths() {
    // --- Part A: sample_ood_f_simul ---
    #[derive(Clone, Copy)]
    struct OodMock<'a> {
        mode: u8, // 0=exhaust, 1=redraw_ok([3,1,5]), 2=eq_01, 3=eq_02, 4=eq_12
        squeeze_calls: &'a Cell<usize>,
        last_advance: &'a RefCell<[u8; 4]>,
    }
    impl<'a> Digest32 for OodMock<'a> {
        fn digest(&self, inputs: &[&[u8]]) -> [u8; 32] {
            let mut out = [0u8; 32];
            self.digest_into(inputs, &mut out);
            out
        }
        fn digest_into(&self, inputs: &[&[u8]], out: &mut [u8; 32]) {
            if inputs.len() == 1 && inputs[0].len() == 35 && inputs[0][32] == 1 {
                self.squeeze_calls.set(self.squeeze_calls.get() + 1);
                let draw = inputs[0][33];
                let counter = inputs[0][34];
                *out = [0u8; 32];
                match self.mode {
                    0 => {
                        // Always return 0 (in M31 subfield -> rejected by circle_point_from_param_f)
                    }
                    1 => {
                        let target = [3u8, 1u8, 5u8][draw as usize];
                        if counter >= target {
                            // Non-M31 element: byte 4 nonzero -> t.0[1] != 0
                            out[4] = draw + 1;
                            out[8] = counter + 7;
                        }
                    }
                    2 => {
                        // pts[0] == pts[1] != pts[2]
                        out[4] = if draw == 2 { 9 } else { 3 };
                    }
                    3 => {
                        // pts[0] == pts[2] != pts[1]
                        out[4] = if draw == 1 { 9 } else { 3 };
                    }
                    4 => {
                        // pts[1] == pts[2] != pts[0]
                        out[4] = if draw == 0 { 9 } else { 3 };
                    }
                    _ => unreachable!(),
                }
            } else if inputs.len() == 1 && inputs[0].len() == 36 && inputs[0][32] == 2 {
                self.last_advance.borrow_mut().copy_from_slice(&inputs[0][32..36]);
                *out = [0xEE; 32];
            } else {
                // Absorb call
                *out = [0xAA; 32];
            }
        }
    }

    // 6a.1: OOD_MAX_ATTEMPTS = 16 exhaustion
    {
        let calls = Cell::new(0usize);
        let adv = RefCell::new([0u8; 4]);
        let m = OodMock { mode: 0, squeeze_calls: &calls, last_advance: &adv };
        assert!(sample_ood_f_simul([0x11; 32], &[0u8; 16], m).is_none());
        assert_eq!(calls.get(), OOD_MAX_ATTEMPTS as usize);
    }
    // 6a.2: counter > 0 M-subfield redraw branch (counters = [3, 1, 5])
    {
        let calls = Cell::new(0usize);
        let adv = RefCell::new([0u8; 4]);
        let m = OodMock { mode: 1, squeeze_calls: &calls, last_advance: &adv };
        let (pts, next) = sample_ood_f_simul([0x11; 32], &[0u8; 16], m)
            .expect("OOD redraw branch should succeed");
        assert_ne!(pts[0], pts[1]);
        assert_ne!(pts[0], pts[2]);
        assert_ne!(pts[1], pts[2]);
        assert_eq!(calls.get(), (3 + 1) + (1 + 1) + (5 + 1));
        assert_eq!(*adv.borrow(), [2, 3, 1, 5]);
        assert_eq!(next, [0xEE; 32]);
    }
    // 6a.3: pairwise equal-point rejection (0==1, 0==2, 1==2)
    for mode in [2u8, 3u8, 4u8] {
        let calls = Cell::new(0usize);
        let adv = RefCell::new([0u8; 4]);
        let m = OodMock { mode, squeeze_calls: &calls, last_advance: &adv };
        assert!(
            sample_ood_f_simul([0x11; 32], &[0u8; 16], m).is_none(),
            "pairwise equal OOD mode {mode} must reject"
        );
    }

    // --- Part B: opt6 inlined TranscriptF5::queries ---
    struct QueryMock<'a> {
        blocks: &'a [[u32; 8]],
        squeeze_idx: Cell<usize>,
        advance_count: Cell<usize>,
    }
    impl<'a> Digest32 for &QueryMock<'a> {
        fn digest(&self, inputs: &[&[u8]]) -> [u8; 32] {
            let mut out = [0u8; 32];
            self.digest_into(inputs, &mut out);
            out
        }
        fn digest_into(&self, inputs: &[&[u8]], out: &mut [u8; 32]) {
            if inputs.len() == 1 && inputs[0].len() == 33 && inputs[0][32] == 1 {
                let idx = self.squeeze_idx.get();
                self.squeeze_idx.set(idx + 1);
                let words = self.blocks[idx.min(self.blocks.len() - 1)];
                for i in 0..8 {
                    out[4 * i..4 * i + 4].copy_from_slice(&words[i].to_le_bytes());
                }
            } else if inputs.len() == 1 && inputs[0].len() == 33 && inputs[0][32] == 2 {
                self.advance_count.set(self.advance_count.get() + 1);
                *out = [self.advance_count.get() as u8; 32];
            } else {
                *out = [0x77; 32];
            }
        }
    }

    // 6b.1: duplicate query-candidate skipping across blocks + word-7 boundary (3 duplicates in 24 words)
    {
        // 3 blocks x 8 words = 24 draws; 3 duplicates (100, 100, 102) so 21st unique hits on block 2 word 7!
        let blocks: [[u32; 8]; 4] = [
            [100, 100, 101, 102, 100, 103, 104, 105], // 6 unique (100..=105), 2 dups
            [102, 106, 107, 108, 109, 110, 111, 112], // 7 unique (106..=112), 1 dup
            [113, 114, 115, 116, 117, 118, 119, 120], // 8 unique (113..=120) -> 21st on word 7!
            [999, 998, 997, 996, 995, 994, 993, 992], // triggers break at i=0 of iter=3
        ];
        let mock = QueryMock {
            blocks: &blocks,
            squeeze_idx: Cell::new(0),
            advance_count: Cell::new(0),
        };
        let mut tr = TranscriptF5::resume(&mock, [0x22; 32]);
        let q = tr.queries(34, b"payload").expect("queries duplicate-skip should succeed");
        let expected: [u32; QUERIES] = core::array::from_fn(|i| 100 + i as u32);
        assert_eq!(q, expected);
        // Word-7 boundary: loop completes iter=2 and runs iter=3 squeeze/advance before i=0 break
        assert_eq!(mock.squeeze_idx.get(), 4);
        assert_eq!(mock.advance_count.get(), 4);
    }

    // 6b.2: draws == 64 exhaustion (only 20 distinct indices across all 64 words -> Err)
    {
        let blocks: [[u32; 8]; 8] = [
            [0, 1, 2, 3, 4, 5, 6, 7],
            [8, 9, 10, 11, 12, 13, 14, 15],
            [16, 17, 18, 19, 0, 1, 2, 3],
            [0, 1, 2, 3, 4, 5, 6, 7],
            [0, 1, 2, 3, 4, 5, 6, 7],
            [0, 1, 2, 3, 4, 5, 6, 7],
            [0, 1, 2, 3, 4, 5, 6, 7],
            [0, 1, 2, 3, 4, 5, 6, 7],
        ];
        let mock = QueryMock {
            blocks: &blocks,
            squeeze_idx: Cell::new(0),
            advance_count: Cell::new(0),
        };
        let mut tr = TranscriptF5::resume(&mock, [0x22; 32]);
        assert!(tr.queries(34, b"payload").is_err(), "draws==64 exhaustion must fail");
        assert_eq!(mock.squeeze_idx.get(), 8);
    }

    println!("OOD & queries edge-path checks (exhaustion, M-redraw [3,1,5], 3x equal-pt, dup-skip/word-7, 64-draw fail): passed");
}

/// Covers single-tree AND REVIEW-BINCU.md §5 item 7 lockstep pair-Merkle structural errors
/// plus duplicate folded-leaf inconsistency (`merged_tree_f5` at `f5w24_one_tx.rs:708-714`).
fn check_merkle_structure_pair_and_dup_folded() {
    let hash = LegacyHashFn(HOST_HASH);
    let prefix: [u8; 2] = [0x52, TREE_ARITY as u8];

    let mut wc_full: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, TREE_LEVELS as u32)).collect();
    wc_full.sort_unstable();
    let (sib_full, par_full) = multiproof_counts(&wc_full);
    assert_eq!(sib_full, SLOT_NODES[0]);
    assert_eq!(sib_full, SLOT_NODES[1]);

    let mut wc_fold: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, (TREE_LEVELS - 2) as u32)).collect();
    wc_fold.sort_unstable();
    let (sib_fold, par_fold) = multiproof_counts(&wc_fold);
    assert_eq!(sib_fold, SLOT_NODES[2]);

    let build_synthetic = |tag: &[u8], indices: &[u32], cap: usize| -> ([u8; 32], [[u8; 32]; QUERIES], Vec<u8>, usize) {
        let mut leaves = [[0u8; 32]; QUERIES];
        for (i, &idx) in indices.iter().enumerate() {
            leaves[i] = hash.digest(&[tag, b"LEAF", &idx.to_le_bytes()]);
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
                        let s = hash.digest(&[tag, b"SIB", &(depth as u32).to_le_bytes(), &child.to_le_bytes()]);
                        nodes.extend_from_slice(&s);
                        child_hashes.push(s);
                    }
                }
                next_ix.push(p);
                next_val.push(hash.digest(&[&prefix, &child_hashes[0], &child_hashes[1]]));
            }
            cur_ix = next_ix;
            cur_val = next_val;
        }
        let used = nodes.len();
        nodes.resize(cap * 32, 0u8);
        (cur_val[0], leaves, nodes, used)
    };

    // Single-tree worst-case and structural checks
    let (root_wc, leaves_wc, nodes_wc, used_wc) = build_synthetic(b"T0", &wc_full, SLOT_NODES[0]);
    let (root_wc1, leaves_wc1, nodes_wc1, used_wc1) = build_synthetic(b"T1", &wc_full, SLOT_NODES[1]);
    assert_eq!(used_wc, SLOT_NODES[0] * 32);
    assert_eq!(used_wc1, SLOT_NODES[1] * 32);

    let mut ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut val = leaves_wc;
    f5w24_one_tx::verify_parents_f5(hash, &root_wc, &mut ix, &mut val, QUERIES, &nodes_wc)
        .expect("worst-case verify_parents_f5 failed");

    // --- Item 7a: Lockstep pair Merkle verifier (`verify_parents_pair_prefixed_f5`) ---
    // Valid worst-case pair
    let mut p_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut p_v0 = leaves_wc;
    let mut p_v1 = leaves_wc1;
    f5w24_one_tx::verify_parents_pair_f5(
        hash, &root_wc, &root_wc1, &mut p_ix, &mut p_v0, &mut p_v1, QUERIES, &nodes_wc, &nodes_wc1,
    ).expect("worst-case verify_parents_pair_f5 failed");

    // Unsorted indices
    let mut bad_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut bv0 = leaves_wc;
    let mut bv1 = leaves_wc1;
    bad_ix.swap(0, 1);
    bv0.swap(0, 1);
    bv1.swap(0, 1);
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &root_wc, &root_wc1, &mut bad_ix, &mut bv0, &mut bv1, QUERIES, &nodes_wc, &nodes_wc1).is_err());

    // Duplicate indices
    let mut dup_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut dv0 = leaves_wc;
    let mut dv1 = leaves_wc1;
    dup_ix[1] = dup_ix[0];
    dv0[1] = dv0[0];
    dv1[1] = dv1[0];
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &root_wc, &root_wc1, &mut dup_ix, &mut dv0, &mut dv1, QUERIES, &nodes_wc, &nodes_wc1).is_err());

    // Out-of-range index
    let mut oob_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut ov0 = leaves_wc;
    let mut ov1 = leaves_wc1;
    oob_ix[QUERIES - 1] = 1u32 << TREE_LEVELS;
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &root_wc, &root_wc1, &mut oob_ix, &mut ov0, &mut ov1, QUERIES, &nodes_wc, &nodes_wc1).is_err());

    // n == 0
    let mut z_ix = [0u32; QUERIES];
    let mut zv0 = [[0u8; 32]; QUERIES];
    let mut zv1 = [[0u8; 32]; QUERIES];
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &root_wc, &root_wc1, &mut z_ix, &mut zv0, &mut zv1, 0, &nodes_wc, &nodes_wc1).is_err());

    // nodes0.len() != nodes1.len()
    let mut m_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut mv0 = leaves_wc;
    let mut mv1 = leaves_wc1;
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &root_wc, &root_wc1, &mut m_ix, &mut mv0, &mut mv1, QUERIES, &nodes_wc, &nodes_wc1[..used_wc1 - 32]).is_err());

    // Both truncated
    let mut t_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut tv0 = leaves_wc;
    let mut tv1 = leaves_wc1;
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &root_wc, &root_wc1, &mut t_ix, &mut tv0, &mut tv1, QUERIES, &nodes_wc[..used_wc - 32], &nodes_wc1[..used_wc1 - 32]).is_err());

    // Wrong root0 and wrong root1 separately
    let mut bad_r0 = root_wc;
    bad_r0[0] ^= 1;
    let mut r_ix: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut rv0 = leaves_wc;
    let mut rv1 = leaves_wc1;
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &bad_r0, &root_wc1, &mut r_ix, &mut rv0, &mut rv1, QUERIES, &nodes_wc, &nodes_wc1).is_err());

    let mut bad_r1 = root_wc1;
    bad_r1[31] ^= 1;
    let mut r_ix2: [u32; QUERIES] = wc_full.clone().try_into().unwrap();
    let mut rv0_2 = leaves_wc;
    let mut rv1_2 = leaves_wc1;
    assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &root_wc, &bad_r1, &mut r_ix2, &mut rv0_2, &mut rv1_2, QUERIES, &nodes_wc, &nodes_wc1).is_err());

    // Clustered pair with trailing nonzero in nodes0 only and nodes1 only
    let clustered: Vec<u32> = (0..QUERIES as u32).collect();
    let (rc0, lc0, nc0, uc0) = build_synthetic(b"C0", &clustered, SLOT_NODES[0]);
    let (rc1, lc1, nc1, uc1) = build_synthetic(b"C1", &clustered, SLOT_NODES[1]);
    assert_eq!(uc0, uc1);
    let mut c_ix: [u32; QUERIES] = clustered.clone().try_into().unwrap();
    let mut cv0 = lc0;
    let mut cv1 = lc1;
    f5w24_one_tx::verify_parents_pair_f5(hash, &rc0, &rc1, &mut c_ix, &mut cv0, &mut cv1, QUERIES, &nc0, &nc1)
        .expect("clustered pair failed");
    for &tail_off in &[uc0, SLOT_NODES[0] * 32 - 1] {
        let mut nz0 = nc0.clone();
        nz0[tail_off] = 1;
        let mut ix0: [u32; QUERIES] = clustered.clone().try_into().unwrap();
        let (mut a0, mut a1) = (lc0, lc1);
        assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &rc0, &rc1, &mut ix0, &mut a0, &mut a1, QUERIES, &nz0, &nc1).is_err());

        let mut nz1 = nc1.clone();
        nz1[tail_off] = 1;
        let mut ix1: [u32; QUERIES] = clustered.clone().try_into().unwrap();
        let (mut b0, mut b1) = (lc0, lc1);
        assert!(f5w24_one_tx::verify_parents_pair_f5(hash, &rc0, &rc1, &mut ix1, &mut b0, &mut b1, QUERIES, &nc0, &nz1).is_err());
    }

    // --- Item 7b: Duplicate folded-leaf inconsistency (`merged_tree_f5` at `f5w24_one_tx.rs:708-714`) ---
    // Queries 0 and 1 share u/4 = 0; queries 2..21 have distinct u/4 = 1..20 (20 unique folded indices).
    let mut dup_queries = [0u32; QUERIES];
    dup_queries[0] = 0; // u/4 = 0
    dup_queries[1] = 1; // u/4 = 0 (duplicate folded leaf!)
    for i in 2..QUERIES {
        dup_queries[i] = ((i - 1) as u32) * 4;
    }
    let uniq_f: Vec<u32> = (0..(QUERIES - 1) as u32).collect();
    let mut syn_proof = vec![0u8; PROOF_BYTES];
    const FOLD_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
    // Populate distinct folded leaves + salts for each unique folded index, duplicating index 0 into query 0 and query 1
    let mut f_leaf_hashes = Vec::with_capacity(uniq_f.len());
    for (pos, &f_idx) in uniq_f.iter().enumerate() {
        let mut payload = [0u8; 192]; // 160 B folded leaf + 32 B salt
        payload[0] = (pos as u8).wrapping_add(1);
        payload[160] = (pos as u8).wrapping_add(0x80);
        let h = hash.digest(&[&[0x10u8, 0x72u8], &payload]);
        f_leaf_hashes.push(h);
        if f_idx == 0 {
            for qi in [0usize, 1usize] {
                let off = OFF_OPENINGS + qi * OPENING_BYTES + FOLD_OFF;
                syn_proof[off..off + 192].copy_from_slice(&payload);
            }
        } else {
            let qi = (f_idx as usize) + 1;
            let off = OFF_OPENINGS + qi * OPENING_BYTES + FOLD_OFF;
            syn_proof[off..off + 192].copy_from_slice(&payload);
        }
    }
    // Build folded multiproof for uniq_f and place into slot 2
    let mut cur_ix = uniq_f.clone();
    let mut cur_val = f_leaf_hashes;
    let mut f_nodes = Vec::new();
    for depth in 0..TREE_LEVELS {
        let mut next_ix = Vec::new();
        let mut next_val = Vec::new();
        let mut i = 0;
        while i < cur_ix.len() {
            let p = cur_ix[i] >> 1;
            let base = p << 1;
            let mut ch = [[0u8; 32]; 2];
            for slot in 0..2u32 {
                let child = base + slot;
                if i < cur_ix.len() && cur_ix[i] == child {
                    ch[slot as usize] = cur_val[i];
                    i += 1;
                } else {
                    let s = hash.digest(&[b"DF-SIB", &(depth as u32).to_le_bytes(), &child.to_le_bytes()]);
                    f_nodes.extend_from_slice(&s);
                    ch[slot as usize] = s;
                }
            }
            next_ix.push(p);
            next_val.push(hash.digest(&[&prefix, &ch[0], &ch[1]]));
        }
        cur_ix = next_ix;
        cur_val = next_val;
    }
    let f_root = cur_val[0];
    let s2_off = slot_offset(2);
    syn_proof[s2_off..s2_off + f_nodes.len()].copy_from_slice(&f_nodes);

    // Consistent duplicate folded leaf passes!
    f5w24_one_tx::merged_tree_check_f5(&syn_proof, &dup_queries, &f_root, 2, hash)
        .expect("consistent duplicate folded leaf must pass");
    // Inconsistent duplicate folded leaf payload (query 1) rejects!
    let mut bad_dup_val = syn_proof.clone();
    bad_dup_val[OFF_OPENINGS + OPENING_BYTES + FOLD_OFF] ^= 1;
    assert!(
        f5w24_one_tx::merged_tree_check_f5(&bad_dup_val, &dup_queries, &f_root, 2, hash).is_err(),
        "inconsistent duplicate folded leaf payload must reject"
    );
    // Inconsistent duplicate folded leaf salt (query 1) rejects!
    let mut bad_dup_salt = syn_proof.clone();
    bad_dup_salt[OFF_OPENINGS + OPENING_BYTES + FOLD_OFF + 160] ^= 1;
    assert!(
        f5w24_one_tx::merged_tree_check_f5(&bad_dup_salt, &dup_queries, &f_root, 2, hash).is_err(),
        "inconsistent duplicate folded leaf salt must reject"
    );

    println!(
        "Merkle single + opt7 pair structural + duplicate folded-leaf checks (arity={TREE_ARITY}, levels={TREE_LEVELS}): passed | wc_full_sibs={sib_full} ({par_full} parents) | wc_fold_sibs={sib_fold} ({par_fold} parents)"
    );
}

fn check_point_weights_g(rng: &mut Rng) {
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
        let a0 = rng.g();
        let a1 = rng.g();
        let mat = w.materialize(kappa);
        let w1 = fold_f_to_g_dual(&mat, a0);
        let w2 = fold_g(&w1, a1, true);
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
        let mut direct = G::ZERO;
        for j in 0..64 {
            direct = direct.add(w2[j].mul_f(eq[j]));
        }
        let fast = w.at_table_g([a0, a1], kappa, r, &eq, &digits);
        assert_eq!(fast, direct, "PointWeightsF5W24::at_table_g mismatch on trial {trial}");
    }
    println!("PointWeightsF5W24::at_table_g differential check (8 trials): passed");
}

fn flip_limb(proof: &mut [u8], f_offset: usize, limb: usize) {
    let o = f_offset + 4 * limb;
    let v = u32::from_le_bytes(proof[o..o + 4].try_into().unwrap());
    let nv = if v + 1 < P { v + 1 } else { 0 };
    proof[o..o + 4].copy_from_slice(&nv.to_le_bytes());
}

fn main() {
    let kind = std::env::args().nth(1).unwrap_or_else(|| "withdrawal".to_string());
    let mut rng = Rng(0x24f5_2026_1214_0001);
    check_decic_arithmetic(&mut rng);
    check_point_weights_g(&mut rng);
    check_ood_and_queries_edge_paths();
    check_merkle_structure_pair_and_dup_folded();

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
        prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH)
            .expect("prove_f5w24_with_ranks failed");
    assert_eq!(proof.len(), PROOF_BYTES);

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

    // REVIEW-BINCU.md §5 item 3 (native): verify_unobserved_with_slices(Some(CanonicalPublicSlices))
    let pay_bytes = stmt.payment.encode().unwrap();
    let live_tree_bytes = live_tree.encode();
    let afterstate_bytes = stmt.transition.candidate_afterstate.encode();
    let ok_slices = CanonicalPublicSlices {
        pay_bytes: &pay_bytes,
        live_tree_bytes: &live_tree_bytes,
        afterstate_bytes: &afterstate_bytes,
    };
    f5w24_one_tx::verify_unobserved_with_slices(&stmt, Some(ok_slices), &proof, hash)
        .expect("verify_unobserved_with_slices(Some) failed");

    let (guard_joint, guard_base) = check_proof_guard_f5(&stmt, &proof, hash).expect("check_proof_guard_f5 failed");
    assert_eq!(guard_joint, joint_ranks);
    let exp_base_rank = 35 + 4 * QUERIES;
    assert!(guard_base.iter().all(|&r| r == exp_base_rank), "trace_guard_w24 rank drop: {:?}", guard_base);

    let mut g = [G::ZERO; COLS];
    let prep = PreparedF5W24::from_proof(&stmt, &proof, hash, &mut g).unwrap();
    assert_ne!(prep.z[0], prep.z[1]);
    assert_ne!(prep.z[0], prep.z[2]);
    assert_ne!(prep.z[1], prep.z[2]);
    assert!(g[1..COLS].iter().all(|x| x.hi != F::ZERO));
    assert_ne!(prep.alpha[0].hi, F::ZERO);
    assert_ne!(prep.alpha[1].hi, F::ZERO);
    let rr = round_ranks_f5(&prep.point_alpha);
    assert_eq!(rr, [271, 1, 271]);
    let w = PointWeightsF5W24::new(*prep.point_alpha, &prep.z).unwrap();
    let (base_ranks, base_full) = trace_guard_w24(&w, &prep.queries, 3).expect("trace_guard_w24 failed");
    assert_eq!(base_ranks, guard_base);
    assert_eq!(base_full, exp_base_rank);

    let mut c_idx: Vec<u32> = prep.queries.to_vec();
    c_idx.sort_unstable();
    c_idx.dedup();
    let mut f_idx: Vec<u32> = prep.queries.iter().map(|&u| u / 4).collect();
    f_idx.sort_unstable();
    f_idx.dedup();
    let (used_c, par_c) = multiproof_counts(&c_idx);
    let (used_f, par_f) = multiproof_counts(&f_idx);
    assert_eq!(sha_parents.get(), 2 * par_c + par_f);

    let mut ood_non_m = [0usize; 3];
    for p in 0..3 {
        let base = OFF_OOD + p * COLS * F_BYTES;
        for c in 0..COLS {
            let v = F::from_le_bytes(&proof[base + c * F_BYTES..base + (c + 1) * F_BYTES]).unwrap();
            if (v.0[1] | v.0[2] | v.0[3] | v.0[4]) != 0 {
                ood_non_m[p] += 1;
            }
        }
        assert_eq!(ood_non_m[p], COLS);
    }

    // Extended mutation rejection suite (original 561 + REVIEW-BINCU.md §5 items 3, 4, 5)
    let mut tested = 0usize;
    let mut rejected = 0usize;

    // Item 3 (native): CanonicalPublicSlices mutations (3)
    {
        let mut check_rej_slices = |slices: CanonicalPublicSlices<'_>, desc: &str| {
            tested += 1;
            if f5w24_one_tx::verify_unobserved_with_slices(&stmt, Some(slices), &proof, hash).is_err() {
                rejected += 1;
            } else {
                panic!("slices mutation NOT rejected: {desc}");
            }
        };
        let mut bad_pay = pay_bytes;
        bad_pay[280] ^= 1; // delivery_digest[0]
        check_rej_slices(
            CanonicalPublicSlices { pay_bytes: &bad_pay, live_tree_bytes: &live_tree_bytes, afterstate_bytes: &afterstate_bytes },
            "slices.pay_bytes.delivery_digest",
        );
        let mut bad_live = live_tree_bytes;
        bad_live[8] ^= 1;
        check_rej_slices(
            CanonicalPublicSlices { pay_bytes: &pay_bytes, live_tree_bytes: &bad_live, afterstate_bytes: &afterstate_bytes },
            "slices.live_tree_bytes",
        );
        let mut bad_after = afterstate_bytes;
        bad_after[8] ^= 1;
        check_rej_slices(
            CanonicalPublicSlices { pay_bytes: &pay_bytes, live_tree_bytes: &live_tree_bytes, afterstate_bytes: &bad_after },
            "slices.afterstate_bytes",
        );
    }

    let mut check_rej = |mut_proof: &[u8], mut_stmt: &aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24, desc: &str| {
        tested += 1;
        if f5w24_one_tx::verify_unobserved(mut_stmt, mut_proof, hash).is_err() {
            rejected += 1;
        } else {
            panic!("mutation NOT rejected: {desc}");
        }
    };

    // 1. All 4*COLS = 120 row-27 claims (240)
    let r27_off = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES - 4 * COLS * F_BYTES;
    for idx in 0..(4 * COLS) {
        for limb in [0usize, 4usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, r27_off + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("row27[{idx}].limb[{limb}]"));
        }
    }
    // 2. All 3 * COLS = 90 simultaneous OOD endpoints (180)
    for p in 0..3 {
        let base = OFF_OOD + p * COLS * F_BYTES;
        for idx in 0..COLS {
            for limb in [0usize, 4usize] {
                let mut m = proof.clone();
                flip_limb(&mut m, base + idx * F_BYTES, limb);
                check_rej(&m, &stmt, &format!("ood[{p}][{idx}].limb[{limb}]"));
            }
        }
    }
    // 3. Semantic sumcheck rounds (all 10 rounds: c0, c2, c27 = 60)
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
    // 4. Opening fold relation rounds round0 and round1 in G (12)
    let fold_coeffs = ROUND_BYTES / G_BYTES;
    for (name, base) in [("round0", OFF_ROUND0), ("round1", OFF_ROUND1)] {
        for &c_idx in &[0usize, fold_coeffs / 2, fold_coeffs - 1] {
            for half_off in [0usize, 20usize] {
                let mut m = proof.clone();
                flip_limb(&mut m, base + c_idx * G_BYTES + half_off, 0);
                check_rej(&m, &stmt, &format!("{name}.coeff[{c_idx}].half[{half_off}]"));
            }
        }
    }
    // 5. Final 6 quadratic sumcheck rounds in G (24)
    for b in 0..6 {
        for &c_idx in &[0usize, 1usize] {
            for half_off in [0usize, 20usize] {
                let mut m = proof.clone();
                flip_limb(&mut m, OFF_CERTIFICATE + 80 * b + 40 * c_idx + half_off, 0);
                check_rej(&m, &stmt, &format!("cert[{b}].c{c_idx}.half[{half_off}]"));
            }
        }
    }
    // 6. Merkle multiproof mutations across all 3 trees
    let tree_used = [used_c, used_c, used_f];
    for tree in 0..3 {
        let base = slot_offset(tree);
        let cap = SLOT_NODES[tree];
        let used = tree_used[tree];
        let mut m = proof.clone();
        m[base] ^= 1;
        check_rej(&m, &stmt, &format!("merkle[{tree}].first_sib"));
        let mut m = proof.clone();
        m[base + (used - 1) * 32 + 31] ^= 1;
        check_rej(&m, &stmt, &format!("merkle[{tree}].last_used_sib"));
        if used >= 2 {
            let mut m = proof.clone();
            let a = m[base..base + 32].to_vec();
            let b = m[base + 32..base + 64].to_vec();
            m[base..base + 32].copy_from_slice(&b);
            m[base + 32..base + 64].copy_from_slice(&a);
            check_rej(&m, &stmt, &format!("merkle[{tree}].swap_sib_0_1"));
        }
        if used < cap {
            for &tail_off in &[base + used * 32, base + cap * 32 - 1] {
                let mut m = proof.clone();
                m[tail_off] = 1;
                check_rej(&m, &stmt, &format!("merkle[{tree}].trailing_nonzero[{tail_off}]"));
            }
        }
    }
    // 7. Structural byte flips across header, roots, inactive, final, openings, geometry
    let offsets = [
        0usize, 7, 8, OFF_SEMANTIC, OFF_SEMANTIC + 57, OFF_INACTIVE, OFF_INACTIVE + 20,
        OFF_FOLDED_ROOT, OFF_FINAL, OFF_FINAL + 20, OFF_OPENINGS, OFF_OPENINGS + 512,
        OFF_OPENINGS + 532, OFF_OPENINGS + 672, OFF_OPENINGS + 704,
        OFF_OPENINGS + 736, OFF_OPENINGS + 756, OFF_OPENINGS + 896, OFF_GEOMETRY,
    ];
    for &off in &offsets {
        let mut m = proof.clone();
        m[off] ^= 1;
        check_rej(&m, &stmt, &format!("byte[{off}]"));
    }
    // 7b. REVIEW-BINCU.md §5 item 4a: parse_shape_f5 reserved bytes 9..16 (7)
    for off in 9..16usize {
        let mut m = proof.clone();
        m[off] ^= 1;
        check_rej(&m, &stmt, &format!("header.reserved[{off}]"));
    }
    // 7c. REVIEW-BINCU.md §5 item 4b: parse_record_f5 tag and length headers for all 28 rows 0..=27 (56)
    {
        let mut at = OFF_SEMANTIC + 32;
        for row in 0..=27u8 {
            let size = row_shape_f5(row).unwrap().1;
            let mut m_tag = proof.clone();
            m_tag[at] ^= 1;
            check_rej(&m_tag, &stmt, &format!("sem_record[{row}].tag"));
            let mut m_len = proof.clone();
            m_len[at + 1] ^= 1;
            check_rej(&m_len, &stmt, &format!("sem_record[{row}].len"));
            at += 5 + size;
        }
        assert_eq!(at, OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES);
    }
    // 8. Non-canonical >= p limb injections (original 8 + REVIEW-BINCU.md §5 item 5)
    let mask_sum_off = OFF_SEMANTIC + 32 + 16 * 5 + 32 + 5;
    // Original 8 with P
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
        let mut m = proof.clone();
        m[off..off + 4].copy_from_slice(&P.to_le_bytes());
        check_rej(&m, &stmt, &format!("noncanon_P[{off}]"));
    }
    // Item 5: 0x7FFF_FFFF, 0x8000_0000, and 0xFFFF_FFFF across chunks32 lo/hi, chunks8 remainder
    // (OFF_OPENINGS - 16..OFF_OPENINGS), C1 base cols, row-16 mask_sum, row-27 claims, OFF_CERTIFICATE, OFF_GEOMETRY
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
    for &(label, off) in &item5_offsets {
        for &(vname, val) in &bad_vals {
            let mut m = proof.clone();
            m[off..off + 4].copy_from_slice(&val.to_le_bytes());
            check_rej(&m, &stmt, &format!("item5.{label}.{vname}"));
        }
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
        "v2_record_fixture({kind}): OK | arity={TREE_ARITY} | levels={TREE_LEVELS} | queries={QUERIES} | proof_bytes={} | attempt={} | round_ranks={:?} | joint_ranks={:?} | base_trace_guard=27x{} | ood_non_m={:?}/{} | used_sibs=[{},{},{}]/{:?} | sha_calls={} (transcript={}, leaves={}, parents={}) | sha_bytes={} | mutations={}/{} | sha256={}",
        proof.len(), attempt, rr, joint_ranks, base_full,
        ood_non_m, COLS,
        used_c, used_c, used_f, SLOT_NODES,
        sha_calls.get(), transcript_calls, sha_leaves.get(), sha_parents.get(),
        sha_bytes.get(), rejected, tested, sha_hex(&proof)
    );
}
