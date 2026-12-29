//! Complete host-native hardened F5H proof generation, verification, joint F-rank + 27-col M31
//! trace_guard audit, 3-OOD PointWeightsF5W24 differential check, and 464-mutation rejection suite.
//!
//! Usage: f5h_fixture <withdrawal|transfer>

use aspis_core::digest::LegacyHashFn;
use aspis_core::field::quintic::{circle_point_from_param_f, Quintic as F};
use aspis_core::field::{M31, P};
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{
    COLS, F_BYTES, OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_INACTIVE,
    OFF_NODES, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1, OFF_SEMANTIC, OFF_Y1, PROOF_BYTES,
    ROW28_RECORD_BYTES, SEMANTIC_PREFIX_BYTES,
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

fn sha_hex(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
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
    f5w24_one_tx::verify_unobserved(&stmt, &proof, hash).expect("verify_unobserved failed");

    // Verify Phase-B check_proof_guard_f5 (uses PreparedF5W24, COLS=30, joint F-rank + 27-col M31 trace_guard!)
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

    // Full extended mutation rejection suite (464 mutations covering H1, H2, D, 3 OOD draws!)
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
    // 2. All COLS = 30 row-28 OOD0 endpoints (60)
    for idx in 0..COLS {
        for limb in [0usize, 4usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, r28_off + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("row28[{idx}].limb[{limb}]"));
        }
    }
    // 3. All COLS = 30 row-29 OOD1 endpoints (60)
    for idx in 0..COLS {
        for limb in [0usize, 4usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, r29_off + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("row29[{idx}].limb[{limb}]"));
        }
    }
    // 4. All COLS = 30 y2 OOD2 endpoints (60)
    for idx in 0..COLS {
        for limb in [0usize, 4usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, OFF_Y1 + idx * F_BYTES, limb);
            check_rej(&m, &stmt, &format!("y2[{idx}].limb[{limb}]"));
        }
    }
    // 5. First coefficient of all 10 sumcheck rounds (20)
    // Rows 0..=16 precede rounds 17..=26: c1_root(32) + 17*5 headers + c2_root(32) + mask_sum(20)
    let rounds_off = OFF_SEMANTIC + 32 + 17 * 5 + 32 + 20;
    for r in 0..10 {
        let off = rounds_off + r * (5 + 28 * F_BYTES) + 5;
        for limb in [0usize, 4usize] {
            let mut m = proof.clone();
            flip_limb(&mut m, off, limb);
            check_rej(&m, &stmt, &format!("round[{r}].c0.limb[{limb}]"));
        }
    }
    // 6. 18 structural byte flips across every section (incl. C2 H1 at +512 and H2 at +532)
    let offsets = [
        0usize, 7, 8, OFF_SEMANTIC, OFF_SEMANTIC + 47, r29_off, OFF_Y1, OFF_INACTIVE,
        OFF_ROUND0, OFF_FOLDED_ROOT, OFF_ROUND1, OFF_FINAL, OFF_OPENINGS,
        OFF_OPENINGS + 512, OFF_OPENINGS + 532, OFF_NODES, OFF_NODES + 761 * 32,
        OFF_CERTIFICATE, OFF_GEOMETRY,
    ];
    for &off in &offsets {
        let mut m = proof.clone();
        m[off] ^= 1;
        check_rej(&m, &stmt, &format!("byte[{off}]"));
    }
    // 7. 3 non-canonical >= p limb injections (row29, y2, and C2 H2 opening)
    for &off in &[r29_off, OFF_Y1, OFF_OPENINGS + 532] {
        let mut m = proof.clone();
        m[off..off + 4].copy_from_slice(&P.to_le_bytes());
        check_rej(&m, &stmt, &format!("noncanon[{off}]"));
    }
    // 8. Truncation and extension
    check_rej(&proof[..PROOF_BYTES - 1], &stmt, "truncated");
    let mut ext = proof.clone();
    ext.push(0);
    check_rej(&ext, &stmt, "extended");
    // 9. Statement mutation (fee 37 -> 0)
    let mut bad_stmt = stmt;
    match &mut bad_stmt.payment {
        PaymentPublic24::PrivateTransfer(p) => { p.fee_amount = 0; p.fee_payout_token_account = [0; 32]; }
        PaymentPublic24::Withdrawal(p) => { p.fee_amount = 0; p.fee_payout_token_account = [0; 32]; }
    }
    check_rej(&proof, &bad_stmt, "fee_37_to_0");

    println!(
        "f5h_fixture({kind}): OK | proof_bytes={} | attempt={} | round_ranks={:?} | joint_ranks={:?} | D={:?} | H={:?} | base_trace_guard=27x{} | ood_non_m=({},{},{})/{} | mutations={}/{} | sha256={}",
        proof.len(), attempt, rr, joint_ranks, rd, rh, base_full, r28_non_m, r29_non_m, y2_non_m, COLS, rejected, tested, sha_hex(&proof)
    );
}
