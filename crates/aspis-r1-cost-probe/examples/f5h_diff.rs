//! Differential & AIR-vanishing verification suite for hardened width-24 F5H.
//!
//! Checks:
//!   1. Official Plonky3 0.6.1 width-24 Poseidon2 KAT in M31.
//!   2. `PAIR_EMPTY_ROOTS_24` recursive consistency against `merkle_node_compress_24`.
//!   3. `evaluate_poseidon24_quad_f` vanishes on all 16 local rows and catches `aux` tampering.
//!   4. Shared-selector dual-copy `evaluate_pair_with_selectors_24` matches two independent
//!      calls to `evaluate_literal_24` at random non-Boolean points `alpha in F^10`.
//!   5. Complete width-24 Transfer and Withdrawal traces with `apply_hiding_noise_24`:
//!      - every one of the 27 base columns (`state[0..24]`, `aux[0..3]`) has zero inactive sum;
//!      - both independent copy helpers `H1` and `H2` vanish on inactive rows and sum to 0;
//!      - `terminal_f5w24` (33 theta-lanes, degree-4 mu combination) vanishes on all 1,024 rows
//!        and sums to 0 over `{0,1}^10`;
//!      - single-cell perturbations to state, aux, value_bit, occupancy, H1, and H2 are caught.

use aspis_core::field::quintic::Quintic as F;
use aspis_core::field::{M31, P};
use aspis_statement::pool_v1::f5w24_copy::{
    build_copy_helper_f5w24, evaluate_literal_24, evaluate_pair_with_selectors_24, Selectors24,
    Variant24, ACTIVE_ROW_MASKS_24,
};
use aspis_statement::pool_v1::f5w24_poseidon::{
    evaluate_poseidon24_quad_f, Poseidon24QuadOpeningsF, Poseidon24SelectorsF,
};
use aspis_statement::pool_v1::f5w24_terminal::{terminal_f5w24, COLS_W24, H1_COL_W24, H2_COL_W24};
use aspis_statement::pool_v1::f5w24_trace::{
    apply_hiding_noise_24, build_transfer_trace_24, build_withdrawal_trace_24, Trace24,
};
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, OutputNoteWitness24, PairInputNoteWitness24, PairLeafWitness24,
    PairLiveSnapshot24, PrivateTransferPublic24, WithdrawalPublic24,
};
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_auth_key_24, split_owner, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, permute24, permute24_with_quad_trace, Digest24,
    PAIR_EMPTY_ROOTS_24,
};
use sha2::{Digest as _, Sha256};

fn sha256(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices {
        h.update(s);
    }
    h.finalize().into()
}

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

fn eval_row_point(row: usize) -> [F; 10] {
    core::array::from_fn(|b| if (row >> (9 - b)) & 1 == 1 { F::ONE } else { F::ZERO })
}

fn check_full_trace(
    label: &str,
    trace: &Trace24,
    stmt: &aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24,
    variant: Variant24,
    rng: &mut Rng,
) {
    // 1. Check all 27 base columns are inactive-balanced to zero!
    for c in 0..24 {
        let mut s = M31::ZERO;
        for r in 0..1024 {
            if ((ACTIVE_ROW_MASKS_24[r >> 4] >> (r & 15)) & 1) == 0 {
                s = s.add(trace.state[c][r]);
            }
        }
        assert_eq!(s, M31::ZERO, "{label}: state col {c} inactive sum != 0");
    }
    for a in 0..3 {
        let mut s = M31::ZERO;
        for r in 0..1024 {
            if ((ACTIVE_ROW_MASKS_24[r >> 4] >> (r & 15)) & 1) == 0 {
                s = s.add(trace.aux[a][r]);
            }
        }
        assert_eq!(s, M31::ZERO, "{label}: aux col {a} inactive sum != 0");
    }

    let wide: [F; 17] = core::array::from_fn(|_| rng.f());
    let h1 = build_copy_helper_f5w24(
        &trace.state,
        stmt.transition.live_snapshot.next_pair_index,
        variant,
        wide[13],
        wide[14],
    );
    let h2 = build_copy_helper_f5w24(
        &trace.state,
        stmt.transition.live_snapshot.next_pair_index,
        variant,
        wide[15],
        wide[16],
    );
    let mut h1_sum = F::ZERO;
    let mut h2_sum = F::ZERO;
    for r in 0..1024 {
        let is_act = (ACTIVE_ROW_MASKS_24[r >> 4] >> (r & 15)) & 1 == 1;
        if !is_act {
            assert_eq!(h1[r], F::ZERO, "{label}: inactive row {r} has nonzero H1");
            assert_eq!(h2[r], F::ZERO, "{label}: inactive row {r} has nonzero H2");
        }
        h1_sum = h1_sum.add(h1[r]);
        h2_sum = h2_sum.add(h2[r]);
    }
    assert_eq!(h1_sum, F::ZERO, "{label}: LogUp H1 sum != 0");
    assert_eq!(h2_sum, F::ZERO, "{label}: LogUp H2 sum != 0");

    let mut total = F::ZERO;
    let mut wide_no_mu = wide;
    wide_no_mu[10] = F::ZERO;
    for r in 0..1024 {
        let succ = if (r & 15) == 15 { r - 15 } else { r + 1 };
        let xor12 = r ^ 12;
        let row_vec = |idx: usize| -> [F; COLS_W24] {
            let mut v = [F::ZERO; COLS_W24];
            for c in 0..24 {
                v[c] = F::from_m31(trace.state[c][idx]);
            }
            for a in 0..3 {
                v[24 + a] = F::from_m31(trace.aux[a][idx]);
            }
            v[H1_COL_W24] = h1[idx];
            v[H2_COL_W24] = h2[idx];
            v
        };
        let claims = [row_vec(r), row_vec(succ), row_vec(xor12)];
        let alpha = eval_row_point(r);
        let comp_only = terminal_f5w24(stmt, &claims, &alpha, &wide_no_mu).expect("terminal ok");
        assert_eq!(
            comp_only, F::ZERO,
            "{label}: nonzero AIR residual at row {r} (block {}, local {})",
            r >> 4, r & 15
        );
        let full_val = terminal_f5w24(stmt, &claims, &alpha, &wide).expect("terminal ok");
        total = total.add(full_val);
    }
    assert_eq!(total, F::ZERO, "{label}: total terminal sum != 0");

    // Perturbations: state, aux, value_bit, occupancy, H1 (active), H2 (active)
    let act_row = (0..1024)
        .find(|&r| ((ACTIVE_ROW_MASKS_24[r >> 4] >> (r & 15)) & 1) == 1)
        .expect("active copy row");
    for (name, r_pert, kind, col) in [
        ("poseidon_state", 1 * 16 + 3, 0u8, 7usize),
        ("quad_aux", 1 * 16 + 3, 1u8, 1usize),
        ("value_bit", 1008, 0u8, 0usize),
        ("occupancy", 1017, 0u8, 2usize),
        ("copy_h1", act_row, 2u8, H1_COL_W24),
        ("copy_h2", act_row, 3u8, H2_COL_W24),
    ] {
        let mut bad = trace.clone();
        let mut bh1 = h1;
        let mut bh2 = h2;
        match kind {
            0 => bad.state[col][r_pert] = bad.state[col][r_pert].add(M31::ONE),
            1 => bad.aux[col][r_pert] = bad.aux[col][r_pert].add(M31::ONE),
            2 => bh1[r_pert] = bh1[r_pert].add(F::ONE),
            3 => bh2[r_pert] = bh2[r_pert].add(F::ONE),
            _ => unreachable!(),
        }
        let succ = if (r_pert & 15) == 15 { r_pert - 15 } else { r_pert + 1 };
        let xor12 = r_pert ^ 12;
        let row_vec = |idx: usize| -> [F; COLS_W24] {
            let mut v = [F::ZERO; COLS_W24];
            for c in 0..24 { v[c] = F::from_m31(bad.state[c][idx]); }
            for a in 0..3 { v[24 + a] = F::from_m31(bad.aux[a][idx]); }
            v[H1_COL_W24] = bh1[idx];
            v[H2_COL_W24] = bh2[idx];
            v
        };
        let claims = [row_vec(r_pert), row_vec(succ), row_vec(xor12)];
        let alpha = eval_row_point(r_pert);
        let val = terminal_f5w24(stmt, &claims, &alpha, &wide_no_mu).expect("terminal ok");
        assert_ne!(val, F::ZERO, "{label}: perturbation {name} was NOT caught!");
    }
    println!("  {label}: 27/27 base cols inactive-balanced, 1,024 rows vanished, H1/H2 sums == 0, 6/6 perturbations caught.");
}

fn main() {
    let mut rng = Rng(0x24f5_2026_1213_0001);

    // 1. Official Plonky3 0.6.1 width-24 KAT
    {
        let mut st: [M31; 24] = core::array::from_fn(|i| M31(i as u32));
        permute24(&mut st);
        let kat24: [u32; 24] = [
            0x2040f051, 0x7261dbfa, 0x4fbd519e, 0x2320ecaf, 0x039ef27c, 0x48d60ad5, 0x73ca17ff,
            0x6023111a, 0x6c5e31e7, 0x373cd90d, 0x75a3ae11, 0x00ecc878, 0x33a7c097, 0x244c2171,
            0x7552a38e, 0x58d20817, 0x00feecb7, 0x47c43c88, 0x30d3001c, 0x24d09ba6, 0x71f241d9,
            0x1c72ab2e, 0x4749f79d, 0x61ff7579,
        ];
        for l in 0..24 {
            assert_eq!(st[l].0, kat24[l], "Plonky3 KAT24 mismatch lane {l}");
        }
        println!("1. Plonky3 0.6.1 width-24 KAT: passed");
    }

    // 2. PAIR_EMPTY_ROOTS_24 recursive check
    {
        assert_eq!(PAIR_EMPTY_ROOTS_24[0], [M31::ZERO; 10]);
        for l in 0..20 {
            let expected = merkle_node_compress_24(&PAIR_EMPTY_ROOTS_24[l], &PAIR_EMPTY_ROOTS_24[l]);
            assert_eq!(PAIR_EMPTY_ROOTS_24[l + 1], expected, "empty root level {}", l + 1);
        }
        println!("2. PAIR_EMPTY_ROOTS_24 (21 levels): passed");
    }

    // 3. Single-block quad Poseidon24 AIR check
    {
        let pre: [M31; 24] = core::array::from_fn(|_| rng.m31());
        let absorb: [M31; 14] = core::array::from_fn(|_| rng.m31());
        let mut st = pre;
        for l in 0..14 { st[l] = st[l].add(absorb[l]); }
        let mut rows = [[M31::ZERO; 24]; 16];
        let mut aux = [[M31::ZERO; 3]; 4];
        let mut rows12 = [[M31::ZERO; 24]; 12];
        rows12[0] = pre;
        permute24_with_quad_trace(&mut st, &mut rows12, &mut aux);
        for r in 0..12 { rows[r] = rows12[r]; }
        for l in 0..14 { rows[12][l] = absorb[l]; }
        let mut ref_st = pre;
        for l in 0..14 { ref_st[l] = ref_st[l].add(absorb[l]); }
        permute24(&mut ref_st);
        assert_eq!(rows[11], ref_st, "quad trace output != permute24");

        for r in 0..16 {
            let succ = if r == 15 { 0 } else { r + 1 };
            let xor12 = r ^ 12;
            let mut loc = [F::ZERO; 16];
            loc[r] = F::ONE;
            let a = if (2..=5).contains(&r) {
                aux[r - 2].map(F::from_m31)
            } else {
                [rng.f(), rng.f(), rng.f()]
            };
            let op = Poseidon24QuadOpeningsF {
                z: rows[r].map(F::from_m31),
                succ_z: rows[succ].map(F::from_m31),
                xor12_z: rows[xor12].map(F::from_m31),
                aux: a,
            };
            let res = evaluate_poseidon24_quad_f(&op, &Poseidon24SelectorsF { block: F::ONE, local: loc });
            assert_eq!(res, [F::ZERO; 7], "poseidon24_quad nonzero at local row {r}");
        }
        let mut loc = [F::ZERO; 16];
        loc[3] = F::ONE;
        let mut a = aux[1].map(F::from_m31);
        a[1] = a[1].add(F::ONE);
        let op = Poseidon24QuadOpeningsF {
            z: rows[3].map(F::from_m31),
            succ_z: rows[4].map(F::from_m31),
            xor12_z: rows[3 ^ 12].map(F::from_m31),
            aux: a,
        };
        let res = evaluate_poseidon24_quad_f(&op, &Poseidon24SelectorsF { block: F::ONE, local: loc });
        assert_ne!(res[6], F::ZERO, "aux perturbation uncaught");
        println!("3. Poseidon24 quad AIR (all 16 local rows + aux soundness): passed");
    }

    // 4. Dual-copy shared-selector vs two independent literal evaluations at random F^10 points
    {
        for trial in 0..16 {
            let alpha: [F; 10] = core::array::from_fn(|_| rng.f());
            let openings: [F; 24] = core::array::from_fn(|_| rng.f());
            let h1_z = rng.f();
            let h2_z = rng.f();
            let lambda1 = rng.f();
            let chi1 = rng.f();
            let lambda2 = rng.f();
            let chi2 = rng.f();
            let append_idx = rng.u64() & ((1 << 20) - 1);
            let variant = if trial & 1 == 0 { Variant24::PrivateTransfer } else { Variant24::Withdrawal };
            let sel = Selectors24::boxed_at_point(&alpha);
            let pair = evaluate_pair_with_selectors_24(
                &openings, h1_z, h2_z, &sel, lambda1, chi1, lambda2, chi2, append_idx, variant,
            );
            let lit1 = evaluate_literal_24(&openings, h1_z, &sel, lambda1, chi1, append_idx, variant);
            let lit2 = evaluate_literal_24(&openings, h2_z, &sel, lambda2, chi2, append_idx, variant);
            assert_eq!(pair.active, lit1.active, "active mismatch on trial {trial}");
            assert_eq!(pair.active, lit2.active, "active2 mismatch on trial {trial}");
            assert_eq!(pair.residual1, lit1.residual, "residual1 mismatch on trial {trial}");
            assert_eq!(pair.residual2, lit2.residual, "residual2 mismatch on trial {trial}");
        }
        println!("4. Dual-copy shared-selector vs literal (16 random F^10 points): passed");
    }

    // 5. Full width-24 Transfer & Withdrawal traces (with balanced hiding noise!)
    {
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

        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600, salt: rng.digest24() };
        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 363, salt: rng.digest24() };
        let t_pub = PrivateTransferPublic24 { expiry_slot: u32::MAX,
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
        let (mut t_trace, t_stmt) =
            build_transfer_trace_24(&t_pub, &input_w, &rec_w, &chg_w, snapshot, 2, 1).expect("transfer trace");
        apply_hiding_noise_24(&mut t_trace, sha256, &[0x11; 32]);
        check_full_trace("Transfer(fee=37, noised)", &t_trace, &t_stmt, Variant24::PrivateTransfer, &mut rng);

        let w_chg = OutputNoteWitness24 { owner_key: rng.digest24(), value: 263, salt: rng.digest24() };
        let w_pub = WithdrawalPublic24 { expiry_slot: u32::MAX,
            pool,
            deployment_domain: domain,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            amount: 700,
            destination_token_account: [0x88; 32],
            change_commitment: note_commitment_24(&w_chg.owner_key, w_chg.value, asset_id, &w_chg.salt),
            fee_amount: 37,
            fee_payout_token_account: [0x99; 32],
            delivery_digest: [0xbb; 32],
        };
        let (mut w_trace, w_stmt) =
            build_withdrawal_trace_24(&w_pub, &input_w, &w_chg, snapshot, 2, 1).expect("withdrawal trace");
        apply_hiding_noise_24(&mut w_trace, sha256, &[0x22; 32]);
        check_full_trace("Withdrawal(fee=37, noised)", &w_trace, &w_stmt, Variant24::Withdrawal, &mut rng);
    }
    println!("ALL HARDENED F5H STATEMENT DIFFERENTIAL AND AIR CHECKS PASSED.");
}
