#![allow(dead_code, unused_imports)]
//! Complete 29-column width-24 native quintic F semantic terminal.
//!
//! Committed columns (29):
//!   0..24  Poseidon2-24 state
//!   24..27 Partial-round auxiliary columns u1, u2, u3
//!   27     Copy helper H (in F)
//!   28     Sumcheck mask D (in F)
//!
//! Disjoint-row base-4 packing packs all semantic constraints into 24 F-lanes;
//! combined with 7 Poseidon2-24 lanes and 1 Copy lane -> 32 theta-lanes (degree 31).

use super::f5_field::*;
use super::f5w24_copy::{evaluate_pair_with_selectors_24, Selectors24, Variant24};
use super::f5w24_poseidon::{
    evaluate_poseidon24_quad_f, Poseidon24QuadOpeningsF, Poseidon24SelectorsF,
};
use super::f5w24_types::{
    PairForestTerminalStatement24, PairLatePublicStatement24, PaymentPublic24, PAIR_CAPACITY_24,
};
use crate::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use crate::poseidon24::{
    Digest24, DOMAIN_CHANGE_SALT, DOMAIN_RECIPIENT_SALT, PAIR_EMPTY_ROOTS_24, POSEIDON24_RATE,
};
use crate::spend::{DOMAIN_NOTE, DOMAIN_NULLIFIER, DOMAIN_OWNER_KEY};
use crate::VALUE_LIMIT;

pub const COLS_W24: usize = 30;
pub const BASE_COLS_W24: usize = 27;
pub const H1_COL_W24: usize = 27;
pub const H2_COL_W24: usize = 28;
pub const D_COL_W24: usize = 29;
pub const PACKED_SEMANTIC_LANES_W24: usize = 24;
pub const THETA_LANES_W24: usize = 7 + PACKED_SEMANTIC_LANES_W24 + 2; // 33 (degree 32)

const VALUE_AUX_BLOCK: usize = 63;

#[inline(always)]
fn lift_m31(v: M31) -> QM31 {
    QM31::from_m31(v)
}

#[inline(always)]
fn bounded_append_carry(mut index: u64) -> usize {
    let mut carry = 0usize;
    while carry < 20 && (index & 1) == 1 {
        index >>= 1u32;
        carry += 1;
    }
    carry
}

fn sum_high(sel: &Selectors24, ranges: &[core::ops::Range<usize>]) -> QM31 {
    let mut acc = QM31::ZERO;
    for r in ranges {
        let mut b = r.start;
        while b < r.end {
            acc = acc.add(sel.high[b]);
            b += 1;
        }
    }
    acc
}

fn add_preweighted(packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24], offset: usize, vals: &[QM31]) {
    let mut i = 0;
    while i < vals.len() {
        let lane = offset + i;
        let grp = lane >> 2u32;
        let slot = lane & 3;
        let mut p = [QM31::ZERO; 4];
        p[slot] = vals[i];
        packed[grp] = packed[grp].add(qm31_pack_base4(&p));
        i += 1;
    }
}

fn add_preweighted_shared(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    offset: usize,
    vals: &[QM31],
    selector: QM31,
) {
    let mut i = 0;
    while i < vals.len() {
        let base_lane = offset + i;
        let grp = base_lane >> 2u32;
        let start_slot = base_lane & 3;
        let take = core::cmp::min(4 - start_slot, vals.len() - i);
        let mut p = [QM31::ZERO; 4];
        let mut s = 0;
        while s < take {
            p[start_slot + s] = vals[i + s];
            s += 1;
        }
        packed[grp] = packed[grp].add(selector.mul(qm31_pack_base4(&p)));
        i += take;
    }
}

#[inline(never)]
fn validate_transition_24(
    pool: [u8; 32],
    domain: [u8; 32],
    transition: &PairLatePublicStatement24,
) -> Result<(), ()> {
    let src = transition.live_snapshot;
    let aft = transition.candidate_afterstate;
    if src.pool != pool
        || src.deployment_domain != domain
        || src.sequence != src.next_pair_index
        || src.next_pair_index >= PAIR_CAPACITY_24
        || src.next_pair_index.checked_add(1) != Some(aft.next_pair_index)
    {
        return Err(());
    }
    let idx = src.next_pair_index;
    let carry = bounded_append_carry(idx);
    let mut level = 0;
    while level < 20 {
        if level != carry {
            let expected = if level < carry || ((idx >> (level as u32)) & 1) == 0 {
                PAIR_EMPTY_ROOTS_24[level]
            } else {
                src.frontier[level]
            };
            if aft.next_frontier[level] != expected {
                return Err(());
            }
        }
        level += 1;
    }
    Ok(())
}

/// Initial (lanes 0..24 -> packed[0..6]) and absorption (lanes 24..48 -> packed[6..12]).
#[inline(never)]
fn add_schedule_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    variant: Variant24,
    z: &[QM31; 24],
    sel: &Selectors24,
) {
    let nodes = sum_high(sel, &[4..25, 33..57]);
    let first_common = sel.high[3]
        .add(sel.high[1])
        .add(sel.high[25])
        .add(sel.high[30]);
    // Option D1 (`B1_packed`): Block 29 (Always) computes T_chg from S + [DOMAIN_CHANGE_SALT, 0^23]
    // and Block 32 (PrivateTransfer) computes T_rec from S + [DOMAIN_RECIPIENT_SALT, 0^23].
    let (transfer_first, fixed, rec_salt_blk, chunk_eight_transfer, chunk_fourteen_transfer) = match variant {
        Variant24::PrivateTransfer => (
            sel.high[27],
            QM31::ZERO,
            sel.high[32],
            sel.high[28],
            sel.high[27],
        ),
        Variant24::Withdrawal => (
            QM31::ZERO,
            sel.high[27]
                .add(sel.high[28])
                .add(sel.high[32]),
            QM31::ZERO,
            QM31::ZERO,
            QM31::ZERO,
        ),
    };

    // Option B3 (domain-separated pair leaf): Blocks 4 and 33 carry
    // PAIR_LEAF_COMPRESSION_TWEAK = MERKLE_NODE_COMPRESSION_V3_TWEAK + 1 in lane 23.
    // Block 4 lane 22 carries input `second_occupied` (constrained on row 1017);
    // Block 33 lane 22 is pinned to 1 on PrivateTransfer and 0 on Withdrawal;
    // Block 33 lanes 10..20 are pinned to 0 on Withdrawal.
    let p_low0 = Prepared::new(sel.low[0]);
    let full_init_sel = p_low0.mul(first_common.add(transfer_first).add(fixed));
    let owner_init = p_low0.mul(sel.high[0]);
    let node_init_sel = p_low0.mul(nodes);
    let in_leaf_init = p_low0.mul(sel.high[4]);
    let out_leaf_init = p_low0.mul(sel.high[33]);
    let pair_leaf_init = in_leaf_init.add(out_leaf_init);
    let (p_right, out_leaf_occ) = match variant {
        Variant24::PrivateTransfer => (Prepared::new(full_init_sel), out_leaf_init),
        Variant24::Withdrawal => (Prepared::new(full_init_sel.add(out_leaf_init)), QM31::ZERO),
    };
    let p_full_node = Prepared::new(full_init_sel.add(node_init_sel).add(owner_init));

    let note_first = sel.high[1].add(sel.high[30]).add(transfer_first);
    let domain = sel.high[3]
        .mul_m31(crate::poseidon24::AUTH_DOMAIN)
        .add(note_first.mul_m31(DOMAIN_NOTE))
        .add(sel.high[25].mul_m31(DOMAIN_NULLIFIER));
    let length = sel.high[3]
        .mul_m31(M31(10))
        .add(note_first.mul_m31(M31(22)))
        .add(sel.high[25].mul_m31(M31(20)));
    let low0_dom = p_low0.mul(domain);
    let low0_len = p_low0.mul(length);
    let lane22_adj = in_leaf_init.mul(z[22]).add(out_leaf_occ);
    let lane23_tweak = node_init_sel
        .mul_m31(MERKLE_NODE_COMPRESSION_V3_TWEAK)
        .add(pair_leaf_init)
        .add(owner_init.mul_m31(crate::poseidon24::OWNER_TWEAK));

    // Pack 24 initial lanes into packed[0..6] before multiplying.
    packed[0] = packed[0].add(p_full_node.mul(qm31_pack_base4(&z[0..4])));
    packed[1] = packed[1].add(p_full_node.mul(qm31_pack_base4(&z[4..8])));
    packed[2] = packed[2]
        .add(p_full_node.mul(qm31_pack_base4(&[z[8], z[9], QM31::ZERO, QM31::ZERO])))
        .add(p_right.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[10], z[11]])));
    packed[3] = packed[3]
        .add(p_right.mul(qm31_pack_base4(&z[12..16])))
        .sub(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, low0_dom, low0_len]));
    packed[4] = packed[4].add(p_right.mul(qm31_pack_base4(&z[16..20])));
    packed[5] = packed[5]
        .add(p_full_node.mul(qm31_pack_base4(&z[20..24])))
        .sub(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, lane22_adj, lane23_tweak]));

    // Absorption row (low[12]): 5 lane thresholds (0, 6, 8, 10, 14) -> 9 muls instead of 24.
    let chunk_six = sel.high[26];
    let chunk_eight = sel.high[2].add(sel.high[31]).add(chunk_eight_transfer);
    let chunk_ten = sel.high[0].add(sel.high[3]).add(nodes);
    let chunk_fourteen = sel.high[1]
        .add(sel.high[25])
        .add(sel.high[30])
        .add(chunk_fourteen_transfer);

    let b0 = fixed.add(sel.high[29]).add(rec_salt_blk);
    let b6 = b0.add(chunk_six);
    let b8 = b6.add(chunk_eight);
    let b10 = b8.add(chunk_ten);
    let b14 = b10.add(chunk_fourteen);

    let p_low12 = Prepared::new(sel.low[12]);
    let s0 = p_low12.mul(b0);
    let s1 = p_low12.mul(b6);
    let s2 = p_low12.mul(b8);
    let s3 = p_low12.mul(b10);
    let s4 = Prepared::new(p_low12.mul(b14));

    let salt_dom = sel.high[29]
        .mul_m31(DOMAIN_CHANGE_SALT)
        .add(rec_salt_blk.mul_m31(DOMAIN_RECIPIENT_SALT));
    let low12_salt_dom = p_low12.mul(salt_dom);

    packed[6] = packed[6]
        .add(s0.mul(qm31_pack_base4(&z[0..4])))
        .sub(qm31_pack_base4(&[low12_salt_dom, QM31::ZERO, QM31::ZERO, QM31::ZERO]));
    packed[7] = packed[7]
        .add(s0.mul(qm31_pack_base4(&[z[4], z[5], QM31::ZERO, QM31::ZERO])))
        .add(s1.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[6], z[7]])));
    packed[8] = packed[8]
        .add(s2.mul(qm31_pack_base4(&[z[8], z[9], QM31::ZERO, QM31::ZERO])))
        .add(s3.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[10], z[11]])));
    packed[9] = packed[9]
        .add(s3.mul(qm31_pack_base4(&[z[12], z[13], QM31::ZERO, QM31::ZERO])))
        .add(s4.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[14], z[15]])));
    packed[10] = packed[10].add(s4.mul(qm31_pack_base4(&z[16..20])));
    packed[11] = packed[11].add(s4.mul(qm31_pack_base4(&z[20..24])));
}

/// 24 private path directions on blocks 57..62 (disjoint from absorption blocks 0..56 -> packed[6..12]).
#[inline(never)]
fn add_path_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    openings: &Poseidon24QuadOpeningsF,
    sel: &Selectors24,
) {
    let path_sel = sum_high(sel, &[57..63]).mul(
        sel.low[1]
            .add(sel.low[5])
            .add(sel.low[9])
            .add(sel.low[13]),
    );
    let bit = openings.z[0];
    let right = path_sel.mul(bit);
    let left = path_sel.sub(right);
    add_preweighted(packed, 24, &[right.mul(bit.sub(QM31::ONE))]);
    let l: [QM31; 10] = core::array::from_fn(|i| openings.succ_z[i].sub(openings.z[1 + i]));
    let r: [QM31; 10] = core::array::from_fn(|i| openings.succ_z[10 + i].sub(openings.z[1 + i]));
    add_preweighted_shared(packed, 25, &l, left);
    add_preweighted_shared(packed, 35, &r, right);
}

#[inline(always)]
fn reconstruct_10_24(v: &[QM31; 24]) -> QM31 {
    let mut acc = v[9];
    let mut i = 9;
    while i > 0 {
        i -= 1;
        acc = acc.add(acc).add(v[i]);
    }
    acc
}

/// Value range & fee conservation on block 63 rows 1008..1015 -> packed[12..21].
#[inline(never)]
fn add_value_lanes_24(
    fee_amount: u32,
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    openings: &Poseidon24QuadOpeningsF,
    sel: &Selectors24,
) {
    let range_sel = sel.high[VALUE_AUX_BLOCK].mul(sel.low[0].add(sel.low[2]).add(sel.low[4]));
    let mut range = [QM31::ZERO; 33];
    let mut i = 0;
    while i < 10 {
        range[i] = openings.z[i].square().sub(openings.z[i]);
        range[10 + i] = openings.succ_z[i].square().sub(openings.succ_z[i]);
        range[20 + i] = openings.xor12_z[i].square().sub(openings.xor12_z[i]);
        i += 1;
    }
    let rec = reconstruct_10_24(&openings.z)
        .add(reconstruct_10_24(&openings.succ_z).mul_m31(M31(1 << 10u32)))
        .add(reconstruct_10_24(&openings.xor12_z).mul_m31(M31(1 << 20u32)));
    range[30] = openings.z[10].sub(rec);
    range[31] = openings.succ_z[10];
    range[32] = openings.xor12_z[10];
    add_preweighted_shared(packed, 48, &range, range_sel);

    let cons_sel = sel.row(16 * VALUE_AUX_BLOCK + 6);
    let mut partial = [QM31::ZERO; 31];
    let mut prec = QM31::ZERO;
    let mut bit = 0;
    while bit < 30 {
        let (val, sq_sub) = if bit < 7 {
            (openings.z[3 + bit], range[3 + bit])
        } else if bit < 16 {
            let v = openings.z[3 + bit];
            (v, v.square().sub(v))
        } else if bit < 24 {
            let k = bit - 16;
            (openings.succ_z[2 + k], range[12 + k])
        } else {
            let v = openings.succ_z[2 + (bit - 16)];
            (v, v.square().sub(v))
        };
        partial[bit] = sq_sub;
        prec = prec.add(val.mul_m31(M31(1u32 << (bit as u32))));
        bit += 1;
    }
    partial[30] = openings.z[2].sub(prec);
    add_preweighted_shared(packed, 48, &partial, cons_sel);

    let cons_eq = [
        cons_sel.mul(openings.z[0].sub(openings.z[1]).sub(openings.z[2])),
        cons_sel.mul(
            openings.succ_z[0]
                .sub(openings.succ_z[1])
                .sub(lift_m31(M31(fee_amount))),
        ),
    ];
    add_preweighted(packed, 81, &cons_eq);
}

/// Input pair-leaf occupancy on block 63 row 1017 (disjoint from initial blocks 0..56 -> packed[0]).
/// z[0] = second_occupied (linked from block 4 row 64 col 22),
/// z[1] = selected_second (linked from path0_base row 913 col 0).
#[inline(never)]
fn add_occupancy_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    _variant: Variant24,
    z: &[QM31; 24],
    sel: &Selectors24,
) {
    let input = sel.row(16 * VALUE_AUX_BLOCK + 9);
    let occ = z[0];
    let vals = [
        occ.mul(occ.sub(QM31::ONE)),
        z[1].mul(QM31::ONE.sub(occ)),
    ];
    add_preweighted_shared(packed, 0, &vals, input);
}

/// Fast 3-bucket selector-tensor public digest contraction (10 limbs -> 3 packed F-lanes at packed[21..24]).
#[inline(never)]
fn add_public_digest_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    stmt: &PairForestTerminalStatement24,
    z: &[QM31; 24],
    sel: &Selectors24,
) {
    #[inline(always)]
    fn push_digest(dots: &mut [ScalarDot; 10], h: QM31, d: &Digest24) {
        let mut i = 0;
        while i < 10 {
            dots[i].push(h, d[i]);
            i += 1;
        }
    }

    #[inline(always)]
    fn finish_bucket(
        packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
        low: QM31,
        h_sum: QM31,
        dots: [ScalarDot; 10],
        z: &[QM31; 24],
        start: usize,
    ) {
        let p_low = Prepared::new(low);
        let z0 = qm31_pack_base4(&z[start..start + 4]);
        let z1 = qm31_pack_base4(&z[start + 4..start + 8]);
        let z2 = qm31_pack_base4(&[z[start + 8], z[start + 9], QM31::ZERO, QM31::ZERO]);
        let e0 = qm31_pack_base4(&[dots[0].finish(), dots[1].finish(), dots[2].finish(), dots[3].finish()]);
        let e1 = qm31_pack_base4(&[dots[4].finish(), dots[5].finish(), dots[6].finish(), dots[7].finish()]);
        let e2 = qm31_pack_base4(&[dots[8].finish(), dots[9].finish(), QM31::ZERO, QM31::ZERO]);
        packed[21] = packed[21].add(p_low.mul(h_sum.mul(z0).sub(e0)));
        packed[22] = packed[22].add(p_low.mul(h_sum.mul(z1).sub(e1)));
        packed[23] = packed[23].add(p_low.mul(h_sum.mul(z2).sub(e2)));
    }

    let src = &stmt.transition.live_snapshot;
    let aft = &stmt.transition.candidate_afterstate;

    // Bucket A: start = 0, local = 11 (anchor@56, nullifier@26, recipient@28, change@31, next_root@53, carry@33+carry)
    let mut a_sum = sel.high[56]
        .add(sel.high[26])
        .add(sel.high[31])
        .add(sel.high[53]);
    let mut a_dots: [ScalarDot; 10] = core::array::from_fn(|_| ScalarDot::new());
    push_digest(&mut a_dots, sel.high[56], &stmt.payment.anchor_root());
    push_digest(&mut a_dots, sel.high[26], &stmt.payment.nullifier());
    match stmt.payment {
        PaymentPublic24::PrivateTransfer(p) => {
            a_sum = a_sum.add(sel.high[28]);
            push_digest(&mut a_dots, sel.high[28], &p.recipient_commitment);
            push_digest(&mut a_dots, sel.high[31], &p.change_commitment);
        }
        PaymentPublic24::Withdrawal(p) => {
            push_digest(&mut a_dots, sel.high[31], &p.change_commitment);
        }
    }
    push_digest(&mut a_dots, sel.high[53], &aft.next_root);
    let carry = bounded_append_carry(src.next_pair_index);
    if carry < 20 {
        let h = sel.high[33 + carry];
        a_sum = a_sum.add(h);
        push_digest(&mut a_dots, h, &aft.next_frontier[carry]);
    }
    finish_bucket(packed, sel.low[11], a_sum, a_dots, z, 0);

    // Bucket B (start = 10, local = 0: empty_root[level]) & Bucket C (start = 0, local = 12: frontier[level])
    let mut b_sum = QM31::ZERO;
    let mut c_sum = QM31::ZERO;
    let mut b_dots: [ScalarDot; 10] = core::array::from_fn(|_| ScalarDot::new());
    let mut c_dots: [ScalarDot; 10] = core::array::from_fn(|_| ScalarDot::new());
    let mut level = 0;
    while level < 20 {
        let h = sel.high[34 + level];
        if ((src.next_pair_index >> (level as u32)) & 1) == 0 {
            b_sum = b_sum.add(h);
            push_digest(&mut b_dots, h, &PAIR_EMPTY_ROOTS_24[level]);
        } else {
            c_sum = c_sum.add(h);
            push_digest(&mut c_dots, h, &src.frontier[level]);
        }
        level += 1;
    }
    finish_bucket(packed, sel.low[0], b_sum, b_dots, z, 10);
    finish_bucket(packed, sel.low[12], c_sum, c_dots, z, 0);
}

#[inline(never)]
fn semantic_packed_24(
    stmt: &PairForestTerminalStatement24,
    openings: &Poseidon24QuadOpeningsF,
    sel: &Selectors24,
) -> [QM31; PACKED_SEMANTIC_LANES_W24] {
    let variant = match stmt.payment {
        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,
        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,
    };
    let mut packed = [QM31::ZERO; PACKED_SEMANTIC_LANES_W24];
    add_schedule_lanes_24(&mut packed, variant, &openings.z, sel);
    add_path_lanes_24(&mut packed, openings, sel);
    add_value_lanes_24(stmt.payment.fee_amount(), &mut packed, openings, sel);
    add_occupancy_lanes_24(&mut packed, variant, &openings.z, sel);
    add_public_digest_lanes_24(&mut packed, stmt, &openings.z, sel);

    // Scalar lanes at positions 94, 95 (free slots 2, 3 of packed[23]):
    // asset_id sits at lane 7 of rows 2*16+12=44, 28*16+12=460 (transfer), 31*16+12=508.
    let asset_diff = openings.z[7].sub(lift_m31(stmt.payment.asset_id()));
    let input_asset = sel.row(2 * 16 + 12).mul(asset_diff);
    let mut output_scalar = sel.row(31 * 16 + 12).mul(asset_diff);
    match stmt.payment {
        PaymentPublic24::PrivateTransfer(_) => {
            output_scalar = output_scalar.add(sel.row(28 * 16 + 12).mul(asset_diff));
        }
        PaymentPublic24::Withdrawal(p) => {
            output_scalar = output_scalar.add(
                sel.row(16 * VALUE_AUX_BLOCK + 2)
                    .mul(openings.z[10].sub(lift_m31(M31(p.amount)))),
            );
        }
    }
    add_preweighted(&mut packed, 94, &[input_asset, output_scalar]);
    packed
}

#[inline(never)]
fn equality_value_24(left: &[QM31; 10], right: &[QM31; 10]) -> QM31 {
    let mut acc = QM31::ONE;
    let mut i = 0;
    while i < 10 {
        let p = left[i].mul(right[i]);
        let term = QM31::ONE.sub(left[i]).sub(right[i]).add(p.add(p));
        acc = acc.mul(term);
        i += 1;
    }
    acc
}

#[inline(never)]
pub fn terminal_f5w24(
    stmt: &PairForestTerminalStatement24,
    claims: &[[QM31; COLS_W24]; 3],
    alpha: &[QM31; 10],
    wide: &[QM31; 17],
) -> Result<QM31, ()> {
    stmt.payment.validate()?;
    validate_transition_24(
        stmt.payment.pool(),
        stmt.payment.deployment_domain(),
        &stmt.transition,
    )?;
    let openings = alloc::boxed::Box::new(Poseidon24QuadOpeningsF {
        z: claims[0][..24].try_into().unwrap(),
        succ_z: claims[1][..24].try_into().unwrap(),
        xor12_z: claims[2][..24].try_into().unwrap(),
        aux: claims[0][24..27].try_into().unwrap(),
    });
    let sel = Selectors24::boxed_at_point(alpha);
    let mut poseidon_block = QM31::ZERO;
    let mut b = 0;
    while b < 57 {
        poseidon_block = poseidon_block.add(sel.high[b]);
        b += 1;
    }
    let poseidon = evaluate_poseidon24_quad_f(
        &openings,
        &Poseidon24SelectorsF {
            block: poseidon_block,
            local: sel.low,
        },
    );
    let semantic = semantic_packed_24(stmt, &openings, &sel);
    let h1_z = claims[0][H1_COL_W24];
    let h2_z = claims[0][H2_COL_W24];
    let variant = match stmt.payment {
        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,
        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,
    };
    let copy = evaluate_pair_with_selectors_24(
        &openings.z,
        h1_z,
        h2_z,
        &sel,
        wide[13],
        wide[14],
        wide[15],
        wide[16],
        stmt.transition.live_snapshot.next_pair_index,
        variant,
    );

    let p_theta = Prepared::new(wide[12]);
    let mut comp = p_theta.mul_add(copy.residual2, copy.residual1);
    let mut i = semantic.len();
    while i > 0 {
        i -= 1;
        comp = p_theta.mul_add(comp, semantic[i]);
    }
    let mut i = poseidon.len();
    while i > 0 {
        i -= 1;
        comp = p_theta.mul_add(comp, poseidon[i]);
    }
    let z_rand: [QM31; 10] = core::array::from_fn(|k| wide[k]);
    let eq = equality_value_24(&z_rand, alpha);
    let mu = wide[10];
    let mu2 = mu.square();
    // Degree-4 in mu: mu*h1 + mu^2*(1-a)*h1 + mu^3*h2 + mu^4*(1-a)*h2.
    let coeff = mu.add(mu2.mul(QM31::ONE.sub(copy.active)));
    let h_comb = h1_z.add(mu2.mul(h2_z));
    Ok(eq.mul(comp).add(coeff.mul(h_comb)))
}
