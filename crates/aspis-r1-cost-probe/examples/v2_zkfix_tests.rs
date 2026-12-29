//! Focused test suite for the two prover-only ZK128.md privacy fixes:
//! 1. Fresh CSPRNG master seed on every production proof (native and wasm32):
//!    verifies that two proofs of the exact same statement differ and both verify
//!    under `f5w24_one_tx::verify_unobserved` and `check_proof_guard_f5`.
//! 2. Exact rejection sampling for private `F` mask columns (`try_sample_f_uniform`
//!    and `sample_f_uniform_row`): verifies exact `U - R` threshold arithmetic,
//!    all 64-bit limb boundary edge cases, periodicity across `p^5`, 36-byte vs
//!    37-byte retry preimage format, single-rejection recovery, double-rejection
//!    `Error::Semantic` termination, and end-to-end prover rejection/error paths.
//!
//! Usage: v2_zkfix_tests

use aspis_core::digest::LegacyHashFn;
use aspis_core::field::quintic::{ordinary_sample_f, Quintic as F};
use aspis_core::field::{M31, P};
use aspis_core::Digest32;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{OFF_FOLDED_ROOT, OFF_SEMANTIC, PROOF_BYTES, QUERIES};
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::{
    prove_f5w24_with_ranks, sample_f_uniform_row, try_sample_f_uniform, UNIFORM_F_LIMIT_LE_U64,
};
use aspis_r1_cost_probe::f5w24_rank::check_proof_guard_f5;
use aspis_r1_cost_probe::transport::Variant;
use aspis_r1_cost_probe::verifier::Error;
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, OutputNoteWitness24, PairForestTerminalStatement24,
    PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24, PrivateTransferPublic24,
    WithdrawalPublic24,
};
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_auth_key_24, split_owner, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use sha2::{Digest as _, Sha256};
use std::cell::RefCell;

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

fn sha_hex(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn u256_to_le_bytes(limbs: [u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * (i + 1)].copy_from_slice(&limbs[i].to_le_bytes());
    }
    out
}

fn u256_add(a: [u64; 4], b: [u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let s = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = s as u64;
        carry = s >> 64;
    }
    (out, carry != 0)
}

fn u256_sub(a: [u64; 4], b: [u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut borrow = 0i128;
    for i in 0..4 {
        let d = (a[i] as i128) - (b[i] as i128) - borrow;
        if d < 0 {
            out[i] = (d + (1i128 << 64)) as u64;
            borrow = 1;
        } else {
            out[i] = d as u64;
            borrow = 0;
        }
    }
    (out, borrow != 0)
}

fn u256_mul_u64(a: [u64; 4], k: u64) -> ([u64; 4], u64) {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let p = (a[i] as u128) * (k as u128) + carry;
        out[i] = p as u64;
        carry = p >> 64;
    }
    (out, carry as u64)
}

fn p_pow_5_u256() -> [u64; 4] {
    let mut acc = [1u64, 0, 0, 0];
    for _ in 0..5 {
        let (next, hi) = u256_mul_u64(acc, P as u64);
        assert_eq!(hi, 0);
        acc = next;
    }
    acc
}

fn test_rejection_sampling_edge_cases() {
    let f_order = p_pow_5_u256();
    let lim = UNIFORM_F_LIMIT_LE_U64;

    // 1. Exact algebraic identity: U - R is a multiple of f = p^5 and R = U - (U - R) < f.
    let lim_bytes = u256_to_le_bytes(lim);
    assert_eq!(
        ordinary_sample_f(&lim_bytes),
        F::ZERO,
        "U - R must be congruent to 0 mod p^5"
    );
    let (lim_minus_1, b1) = u256_sub(lim, [1, 0, 0, 0]);
    assert!(!b1);
    let f_max = F([P - 1; 5]);
    assert_eq!(
        ordinary_sample_f(&u256_to_le_bytes(lim_minus_1)),
        f_max,
        "U - R - 1 must reduce to (p-1, p-1, p-1, p-1, p-1)"
    );
    // Adding f_order to U - R must overflow 2^256 (i.e. R < f_order).
    let (rem_plus_f, overflowed) = u256_add(lim, f_order);
    assert!(overflowed, "U - R + p^5 must exceed 2^256");
    // Exact check of R = 2^256 - lim = 381116250383543610507298442165971595567872.
    let (r_limbs, borrow_r) = u256_sub([0, 0, 0, 0], lim);
    assert!(borrow_r);
    assert_eq!(r_limbs[3], 0);
    // Expected R in hex: 0x0000000000000000_000000000000045f_ffffe400000045ff_ffffb00000002300
    assert_eq!(r_limbs[0], 0xffff_b000_0000_2300);
    assert_eq!(r_limbs[1], 0xffff_e400_0000_45ff);
    assert_eq!(r_limbs[2], 0x0000_0000_0000_045f);
    // Check rem_plus_f == f - R (since lim + f = 2^256 + (f - R)).
    let (f_minus_r, borrow_fr) = u256_sub(f_order, r_limbs);
    assert!(!borrow_fr);
    assert_eq!(rem_plus_f, f_minus_r);

    // 2. Exact boundary acceptance/rejection checks.
    assert_eq!(try_sample_f_uniform(&[0u8; 32]), Some(F::ZERO));
    assert_eq!(
        try_sample_f_uniform(&u256_to_le_bytes([1, 0, 0, 0])),
        Some(F([1, 0, 0, 0, 0]))
    );
    assert_eq!(
        try_sample_f_uniform(&u256_to_le_bytes([(P - 1) as u64, 0, 0, 0])),
        Some(F([P - 1, 0, 0, 0, 0]))
    );
    assert_eq!(
        try_sample_f_uniform(&u256_to_le_bytes([P as u64, 0, 0, 0])),
        Some(F([0, 1, 0, 0, 0]))
    );
    let (f_minus_1, _) = u256_sub(f_order, [1, 0, 0, 0]);
    assert_eq!(try_sample_f_uniform(&u256_to_le_bytes(f_minus_1)), Some(f_max));
    assert_eq!(try_sample_f_uniform(&u256_to_le_bytes(f_order)), Some(F::ZERO));

    let (lim_minus_f, b2) = u256_sub(lim, f_order);
    assert!(!b2);
    assert_eq!(try_sample_f_uniform(&u256_to_le_bytes(lim_minus_f)), Some(F::ZERO));
    let (lim_minus_2, _) = u256_sub(lim, [2, 0, 0, 0]);
    assert_eq!(
        try_sample_f_uniform(&u256_to_le_bytes(lim_minus_2)),
        Some(F([P - 2, P - 1, P - 1, P - 1, P - 1]))
    );
    // Exact cut line: U - R - 1 accepted, U - R rejected.
    assert_eq!(try_sample_f_uniform(&u256_to_le_bytes(lim_minus_1)), Some(f_max));
    assert_eq!(try_sample_f_uniform(&lim_bytes), None);
    let (lim_plus_1, ov1) = u256_add(lim, [1, 0, 0, 0]);
    assert!(!ov1);
    assert_eq!(try_sample_f_uniform(&u256_to_le_bytes(lim_plus_1)), None);
    assert_eq!(try_sample_f_uniform(&[0xffu8; 32]), None);
    assert_eq!(
        try_sample_f_uniform(&u256_to_le_bytes([u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX])),
        None
    );

    // 3. Per-limb lexicographic boundary tests across all four 64-bit limbs.
    assert!(try_sample_f_uniform(&u256_to_le_bytes([u64::MAX, u64::MAX, u64::MAX, lim[3] - 1])).is_some());
    assert!(try_sample_f_uniform(&u256_to_le_bytes([u64::MAX, u64::MAX, lim[2] - 1, lim[3]])).is_some());
    assert!(try_sample_f_uniform(&u256_to_le_bytes([0, 0, lim[2] + 1, lim[3]])).is_none());
    assert!(try_sample_f_uniform(&u256_to_le_bytes([u64::MAX, lim[1] - 1, lim[2], lim[3]])).is_some());
    assert!(try_sample_f_uniform(&u256_to_le_bytes([0, lim[1] + 1, lim[2], lim[3]])).is_none());
    assert_eq!(
        try_sample_f_uniform(&u256_to_le_bytes([lim[0] - 1, lim[1], lim[2], lim[3]])),
        Some(f_max)
    );
    assert!(try_sample_f_uniform(&u256_to_le_bytes([lim[0], lim[1], lim[2], lim[3]])).is_none());
    assert!(try_sample_f_uniform(&u256_to_le_bytes([lim[0] + 1, lim[1], lim[2], lim[3]])).is_none());

    // 4. Periodicity check: for 2,000 random x < U - R - p^5, try_sample_f_uniform(x) == try_sample_f_uniform(x + p^5).
    // Combined with U - R == q * p^5, this proves every residue in F has exact preimage count q.
    let mut rng = Rng(0x5eed_cafe_1280_0001);
    for _ in 0..2000 {
        let x = [rng.u64(), rng.u64(), rng.u64(), rng.u64() & 0x7fff_ffff_ffff_ffff];
        let (x_plus_f, ov) = u256_add(x, f_order);
        assert!(!ov);
        let a = try_sample_f_uniform(&u256_to_le_bytes(x)).expect("x < 2^255 must be accepted");
        let b = try_sample_f_uniform(&u256_to_le_bytes(x_plus_f)).expect("x+f < 2^255+f must be accepted");
        assert_eq!(a, b, "periodicity mod p^5 failed");
        for &d in &a.0 {
            assert!(d < P, "non-canonical digit");
        }
    }

    // 5. Mock-hash unit tests of `sample_f_uniform_row` (36-byte try 0, 37-byte try 1, 2-reject error).
    struct MockDigest<'a> {
        responses: &'a [[u8; 32]],
        seen: RefCell<Vec<Vec<u8>>>,
    }
    impl<'a> Digest32 for &MockDigest<'a> {
        fn digest(&self, inputs: &[&[u8]]) -> [u8; 32] {
            let mut buf = Vec::new();
            for s in inputs {
                buf.extend_from_slice(s);
            }
            let mut seen = self.seen.borrow_mut();
            let idx = seen.len();
            seen.push(buf);
            self.responses[idx]
        }
    }

    let seed = [0x42u8; 32];
    let row = 0x0102_0304u32;
    let mut expected_36 = Vec::with_capacity(36);
    expected_36.extend_from_slice(&seed);
    expected_36.extend_from_slice(&row.to_le_bytes());
    let mut expected_37 = expected_36.clone();
    expected_37.push(1u8);

    // Case A: accepted on first try (1 call, 36 bytes).
    let b_ok = u256_to_le_bytes([7, 0, 0, 0]);
    let mock_a = MockDigest {
        responses: &[b_ok],
        seen: RefCell::new(Vec::new()),
    };
    let val_a = sample_f_uniform_row(&mock_a, &seed, row).expect("try 0 should accept");
    assert_eq!(val_a, F([7, 0, 0, 0, 0]));
    assert_eq!(mock_a.seen.borrow().len(), 1);
    assert_eq!(mock_a.seen.borrow()[0], expected_36);

    // Case B: rejected on try 0 (x == U - R), accepted on try 1 (x == U - R - 1, 37-byte input).
    let mock_b = MockDigest {
        responses: &[lim_bytes, u256_to_le_bytes(lim_minus_1)],
        seen: RefCell::new(Vec::new()),
    };
    let val_b = sample_f_uniform_row(&mock_b, &seed, row).expect("try 1 should accept");
    assert_eq!(val_b, f_max);
    assert_eq!(mock_b.seen.borrow().len(), 2);
    assert_eq!(mock_b.seen.borrow()[0], expected_36);
    assert_eq!(mock_b.seen.borrow()[1], expected_37);

    // Case C: rejected on try 0 ([0xff; 32]) AND rejected on try 1 (U - R) -> Error::Semantic.
    let mock_c = MockDigest {
        responses: &[[0xffu8; 32], lim_bytes],
        seen: RefCell::new(Vec::new()),
    };
    let err_c = sample_f_uniform_row(&mock_c, &seed, row).expect_err("double rejection must error");
    assert_eq!(err_c, Error::Semantic);
    assert_eq!(mock_c.seen.borrow().len(), 2);
    assert_eq!(mock_c.seen.borrow()[0], expected_36);
    assert_eq!(mock_c.seen.borrow()[1], expected_37);

    println!("rejection_sampling_edge_cases: OK (threshold U-R exact, 4-limb boundaries, 2000 periodicity checks, 36B/37B retry + double-reject error)");
}

fn test_prover_double_rejection_propagates_semantic_error() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static REJ_36: AtomicUsize = AtomicUsize::new(0);
    static REJ_37: AtomicUsize = AtomicUsize::new(0);

    fn forcing_double_reject_hash(inputs: &[&[u8]]) -> [u8; 32] {
        let total: usize = inputs.iter().map(|s| s.len()).sum();
        if total == 36 && inputs.len() == 2 && inputs[0].len() == 32 && inputs[1] == 7u32.to_le_bytes() {
            REJ_36.fetch_add(1, Ordering::Relaxed);
            return u256_to_le_bytes(UNIFORM_F_LIMIT_LE_U64);
        }
        if total == 37
            && inputs.len() == 3
            && inputs[0].len() == 32
            && inputs[1] == 7u32.to_le_bytes()
            && inputs[2] == [1u8]
        {
            REJ_37.fetch_add(1, Ordering::Relaxed);
            return [0xffu8; 32];
        }
        HOST_HASH(inputs)
    }

    let (trace, stmt) = build_fixture(false);
    let err = prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, forcing_double_reject_hash)
        .expect_err("double rejection in derive_balanced_d must return Err(Error::Semantic)");
    assert_eq!(err, Error::Semantic);
    assert_eq!(REJ_36.load(Ordering::Relaxed), 1, "must not retry on Error::Semantic");
    assert_eq!(REJ_37.load(Ordering::Relaxed), 1, "must invoke 37-byte retry exactly once");
    println!("prover_double_rejection_error: OK (1x 36B + 1x 37B -> Err(Error::Semantic), no retry)");
}

fn build_fixture(is_transfer: bool) -> (aspis_statement::pool_v1::f5w24_trace::Trace24, PairForestTerminalStatement24) {
    let mut rng = Rng(0x24f5_2026_1213_0002);
    for _ in 0..880 {
        rng.u64();
    }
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

    if is_transfer {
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
    }
}

fn test_fresh_seed_two_proofs(kind: &str, is_transfer: bool) {
    let (trace, stmt) = build_fixture(is_transfer);
    let hash = LegacyHashFn(HOST_HASH);

    let (p1, r1, a1) =
        prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH).expect("proof 1 failed");
    let (p2, r2, a2) =
        prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH).expect("proof 2 failed");

    assert_eq!(p1.len(), PROOF_BYTES);
    assert_eq!(p2.len(), PROOF_BYTES);
    assert_ne!(p1, p2, "{kind}: two fresh-seed proofs must differ");
    assert_ne!(
        &p1[OFF_SEMANTIC..OFF_SEMANTIC + 32],
        &p2[OFF_SEMANTIC..OFF_SEMANTIC + 32],
        "{kind}: C1 roots must differ"
    );
    assert_ne!(
        &p1[OFF_FOLDED_ROOT..OFF_FOLDED_ROOT + 32],
        &p2[OFF_FOLDED_ROOT..OFF_FOLDED_ROOT + 32],
        "{kind}: folded roots must differ"
    );

    f5w24_one_tx::verify_unobserved(&stmt, &p1, hash).expect("proof 1 failed verification");
    f5w24_one_tx::verify_unobserved(&stmt, &p2, hash).expect("proof 2 failed verification");

    let (gj1, gb1) = check_proof_guard_f5(&stmt, &p1, hash).expect("proof 1 guard failed");
    let (gj2, gb2) = check_proof_guard_f5(&stmt, &p2, hash).expect("proof 2 guard failed");
    assert_eq!(gj1, r1);
    assert_eq!(gj2, r2);
    let exp_base_rank = 35 + 4 * QUERIES;
    assert!(gb1.iter().all(|&x| x == exp_base_rank));
    assert!(gb2.iter().all(|&x| x == exp_base_rank));

    println!(
        "fresh_seed_two_proofs({kind}): OK | proof1_attempt={a1} sha256={} | proof2_attempt={a2} sha256={} | both verified & distinct",
        sha_hex(&p1),
        sha_hex(&p2),
    );
}

#[cfg(feature = "deterministic-test-seed")]
fn test_deterministic_parity_when_enabled() {
    use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;
    let (trace_w, stmt_w) = build_fixture(false);
    let (pw, _, aw) =
        prove_f5w24_fixture_with_ranks(&stmt_w, &trace_w, Variant::S2, HOST_HASH, &[1u8; 32])
            .expect("deterministic withdrawal failed");
    assert_eq!(
        sha_hex(&pw),
        "134e37c31a81b55de5d1ba9823c8aad02af47dfbafd0890f83f8d9fffc73a0cd",
        "deterministic seed=[1;32] withdrawal must match V2-RECORD speed_bench baseline when no draw hits the 2^-117.87 tail"
    );
    let (trace_t, stmt_t) = build_fixture(true);
    let (pt, _, at) =
        prove_f5w24_fixture_with_ranks(&stmt_t, &trace_t, Variant::S2, HOST_HASH, &[1u8; 32])
            .expect("deterministic transfer failed");
    assert_eq!(
        sha_hex(&pt),
        "2e96b166b0d35dd65e5dfd5beb25197daed63e12029245db36f7a0a6a1bec40f",
        "deterministic seed=[1;32] transfer must match V2-RECORD speed_bench baseline when no draw hits the 2^-117.87 tail"
    );
    println!("deterministic_test_seed_parity: OK (wd attempt={aw}, tr attempt={at}, both byte-identical to V2-RECORD)");
}

fn main() {
    test_rejection_sampling_edge_cases();
    test_prover_double_rejection_propagates_semantic_error();
    test_fresh_seed_two_proofs("withdrawal", false);
    test_fresh_seed_two_proofs("transfer", true);
    #[cfg(feature = "deterministic-test-seed")]
    test_deterministic_parity_when_enabled();
    println!("v2_zkfix_tests: ALL PASSED");
}
