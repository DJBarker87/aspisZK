#!/usr/bin/env python3
"""Overlay 2 for native quintic F = M31[X]/(X^5 - X - 6): width-16 terminal in aspis-statement.

Adds `f5_field.rs`, `f5_poseidon.rs`, `f5_copy.rs`, and `f5_terminal.rs` to
`crates/aspis-statement/src/pool_v1/`, reusing the tuned F kernels and single-copy /
single-theta layout from QUINTIC.md, plus host-side F copy helper construction
`build_pool_v1_pair_forest_copy_helper_f5`. Leaves all existing modules untouched.
"""
from pathlib import Path

F5_FIELD_RS = r'''#![allow(dead_code, unused_imports)]
//! Drop-in alias layer over `aspis_core::field::quintic` matching `point_field.rs`.

pub use aspis_core::field::quintic::{
    fold_m31, m31_dot as qm31_m31_dot, pack_base4 as qm31_pack_base4, red1, red_u64,
    sum_products2 as qm31_sum_products2, sum_products3 as qm31_sum_products3,
    sum_products3_prepared as qm31_sum_products3_prepared, sum_products4 as qm31_sum_products4,
    DenseDot, Prepared, Prepared as PreparedQm31Multiplier, Quintic, Quintic as QM31, ScalarDot,
    P_U32, P_U64,
};
pub use aspis_core::field::M31;
'''

F5_POSEIDON_RS = r'''#![allow(dead_code, unused_imports)]
//! Width-16 state-only Poseidon2 terminal in F = M31[X]/(X^5 - X - 6).

use super::f5_field::{
    qm31_m31_dot, qm31_pack_base4, qm31_sum_products3_prepared, red1, red_u64, Prepared,
    Quintic as F, M31, P_U64,
};
use crate::poseidon2::{EXTERNAL_FINAL, EXTERNAL_INITIAL, INTERNAL, RATE};

pub const STATE_ONLY_POSEIDON_COLUMNS: usize = 16;
pub const STATE_ONLY_POSEIDON_PACKED_LANES: usize = 4;
pub const STATE_ONLY_POSEIDON_BLOCK_ROWS: usize = 16;
pub const INTERNAL_SHIFTS_16: [u8; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateOnlyPoseidonOpenings {
    pub z: [F; 16],
    pub succ_z: [F; 16],
    pub xor12_z: [F; 16],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateOnlyPoseidonSelectors {
    pub block: F,
    pub local: [F; 16],
}

#[inline(always)]
fn mat4_row_f(input: &[[u32; 5]; 4], output: usize) -> F {
    let mut out = [0u32; 5];
    let mut limb = 0;
    while limb < 5 {
        let a = input[0][limb] as u64;
        let b = input[1][limb] as u64;
        let c = input[2][limb] as u64;
        let d = input[3][limb] as u64;
        let raw = match output {
            0 => 2 * a + 3 * b + c + d,
            1 => a + 2 * b + 3 * c + d,
            2 => a + b + 2 * c + 3 * d,
            _ => 3 * a + b + c + 2 * d,
        };
        out[limb] = red1(raw);
        limb += 1;
    }
    F(out)
}

#[inline(never)]
pub fn external_linear_lazy_f(state: &mut [F; 16]) {
    let mut g = 0;
    while g < 4 {
        let s = 4 * g;
        let inp = [state[s].0, state[s + 1].0, state[s + 2].0, state[s + 3].0];
        state[s] = mat4_row_f(&inp, 0);
        state[s + 1] = mat4_row_f(&inp, 1);
        state[s + 2] = mat4_row_f(&inp, 2);
        state[s + 3] = mat4_row_f(&inp, 3);
        g += 1;
    }
    let mut sums = [[0u64; 5]; 4];
    let mut col = 0;
    while col < 4 {
        let mut limb = 0;
        while limb < 5 {
            sums[col][limb] = state[col].0[limb] as u64
                + state[4 + col].0[limb] as u64
                + state[8 + col].0[limb] as u64
                + state[12 + col].0[limb] as u64;
            limb += 1;
        }
        col += 1;
    }
    let mut idx = 0;
    while idx < 16 {
        let c = idx & 3;
        let cur = state[idx].0;
        state[idx] = F([
            red1(cur[0] as u64 + sums[c][0]),
            red1(cur[1] as u64 + sums[c][1]),
            red1(cur[2] as u64 + sums[c][2]),
            red1(cur[3] as u64 + sums[c][3]),
            red1(cur[4] as u64 + sums[c][4]),
        ]);
        idx += 1;
    }
}

#[inline(always)]
fn external_local_packed_f(inp: [F; 4]) -> F {
    let mut local = [[0u64; 5]; 4];
    let mut limb = 0;
    while limb < 5 {
        let a = inp[0].0[limb] as u64;
        let b = inp[1].0[limb] as u64;
        let c = inp[2].0[limb] as u64;
        let d = inp[3].0[limb] as u64;
        local[0][limb] = 2 * a + 3 * b + c + d;
        local[1][limb] = a + 2 * b + 3 * c + d;
        local[2][limb] = a + b + 2 * c + 3 * d;
        local[3][limb] = 3 * a + b + c + 2 * d;
        limb += 1;
    }
    let t0 = local[1][4] + local[2][3] + local[3][2];
    let t1 = local[2][4] + local[3][3];
    F([
        red1(local[0][0] + 6 * t0),
        red1(local[0][1] + local[1][0] + t0 + 6 * t1),
        red1(local[0][2] + local[1][1] + local[2][0] + t1 + 6 * local[3][4]),
        red1(local[0][3] + local[1][2] + local[2][1] + local[3][0] + local[3][4]),
        red1(local[0][4] + local[1][3] + local[2][2] + local[3][1]),
    ])
}

#[inline(never)]
pub fn external_linear_packed_f(state: [F; 16]) -> [F; 4] {
    let mut local_packed = [F::ZERO; 4];
    let mut sum = F::ZERO;
    let mut g = 0;
    while g < 4 {
        let s = 4 * g;
        let lp = external_local_packed_f([state[s], state[s + 1], state[s + 2], state[s + 3]]);
        local_packed[g] = lp;
        sum = sum.add(lp);
        g += 1;
    }
    [
        local_packed[0].add(sum),
        local_packed[1].add(sum),
        local_packed[2].add(sum),
        local_packed[3].add(sum),
    ]
}

#[inline(never)]
pub fn internal_linear_lazy_f(state: &mut [F; 16]) {
    let old0 = state[0].0;
    let mut part = [0u64; 5];
    let mut lane = 1;
    while lane < 16 {
        let l = state[lane].0;
        part[0] += l[0] as u64;
        part[1] += l[1] as u64;
        part[2] += l[2] as u64;
        part[3] += l[3] as u64;
        part[4] += l[4] as u64;
        lane += 1;
    }
    let full = [
        part[0] + old0[0] as u64,
        part[1] + old0[1] as u64,
        part[2] + old0[2] as u64,
        part[3] + old0[3] as u64,
        part[4] + old0[4] as u64,
    ];
    state[0] = F([
        red1(part[0] + P_U64 - old0[0] as u64),
        red1(part[1] + P_U64 - old0[1] as u64),
        red1(part[2] + P_U64 - old0[2] as u64),
        red1(part[3] + P_U64 - old0[3] as u64),
        red1(part[4] + P_U64 - old0[4] as u64),
    ]);
    let mut lane = 1;
    while lane < 16 {
        let sh = INTERNAL_SHIFTS_16[lane - 1] as u32;
        let l = state[lane].0;
        state[lane] = F([
            red1(full[0] + ((l[0] as u64) << sh)),
            red1(full[1] + ((l[1] as u64) << sh)),
            red1(full[2] + ((l[2] as u64) << sh)),
            red1(full[3] + ((l[3] as u64) << sh)),
            red1(full[4] + ((l[4] as u64) << sh)),
        ]);
        lane += 1;
    }
}

#[inline(always)]
fn interp3_f(w: [F; 3], c0: &[u32; 16], c1: &[u32; 16], c2: &[u32; 16]) -> [F; 16] {
    let mut out = [F::ZERO; 16];
    let mut lane = 0;
    while lane < 16 {
        let k0 = c0[lane] as u64;
        let k1 = c1[lane] as u64;
        let k2 = c2[lane] as u64;
        out[lane] = F([
            red_u64(w[0].0[0] as u64 * k0 + w[1].0[0] as u64 * k1 + w[2].0[0] as u64 * k2),
            red_u64(w[0].0[1] as u64 * k0 + w[1].0[1] as u64 * k1 + w[2].0[1] as u64 * k2),
            red_u64(w[0].0[2] as u64 * k0 + w[1].0[2] as u64 * k1 + w[2].0[2] as u64 * k2),
            red_u64(w[0].0[3] as u64 * k0 + w[1].0[3] as u64 * k1 + w[2].0[3] as u64 * k2),
            red_u64(w[0].0[4] as u64 * k0 + w[1].0[4] as u64 * k1 + w[2].0[4] as u64 * k2),
        ]);
        lane += 1;
    }
    out
}

#[inline(never)]
fn full_round_m31_f(mut state: [F; 16], rc: &[u32; 16]) -> [F; 16] {
    let mut lane = 0;
    while lane < 16 {
        state[lane] = state[lane].add_m31(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_lazy_f(&mut state);
    state
}

#[inline(never)]
fn full_round_m31_packed_f(mut state: [F; 16], rc: &[u32; 16]) -> [F; 4] {
    let mut lane = 0;
    while lane < 16 {
        state[lane] = state[lane].add_m31(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_packed_f(state)
}

#[inline(never)]
fn full_round_f(mut state: [F; 16], rc: [F; 16]) -> [F; 16] {
    let mut lane = 0;
    while lane < 16 {
        state[lane] = state[lane].add(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_lazy_f(&mut state);
    state
}

#[inline(never)]
fn full_round_packed_f(mut state: [F; 16], rc: [F; 16]) -> [F; 4] {
    let mut lane = 0;
    while lane < 16 {
        state[lane] = state[lane].add(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_packed_f(state)
}

#[inline(never)]
fn internal_round_f(mut state: [F; 16], rc: F) -> [F; 16] {
    state[0] = state[0].add(rc).pow5();
    internal_linear_lazy_f(&mut state);
    state
}

#[inline(never)]
pub fn evaluate_state_only_poseidon_oracle_projected(
    openings: &StateOnlyPoseidonOpenings,
    selectors: &StateOnlyPoseidonSelectors,
) -> [F; 4] {
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1].add(selectors.local[9]).add(selectors.local[10]);
    let internal_low = selectors.local[2]
        .add(selectors.local[3])
        .add(selectors.local[4])
        .add(selectors.local[5])
        .add(selectors.local[6])
        .add(selectors.local[7])
        .add(selectors.local[8]);

    let mut lead_state = openings.z;
    let mut lane = 0;
    while lane < RATE {
        lead_state[lane] = lead_state[lane].add(openings.xor12_z[lane]);
        lane += 1;
    }
    external_linear_lazy_f(&mut lead_state);
    let leading = full_round_m31_packed_f(
        full_round_m31_f(lead_state, &EXTERNAL_INITIAL[0]),
        &EXTERNAL_INITIAL[1],
    );

    let full_w = [selectors.local[1], selectors.local[9], selectors.local[10]];
    let full_even = interp3_f(full_w, &EXTERNAL_INITIAL[2], &EXTERNAL_FINAL[0], &EXTERNAL_FINAL[2]);
    let full_odd = interp3_f(full_w, &EXTERNAL_INITIAL[3], &EXTERNAL_FINAL[1], &EXTERNAL_FINAL[3]);
    let full = full_round_packed_f(full_round_f(openings.z, full_even), full_odd);

    let int_w: [F; 7] = [
        selectors.local[2],
        selectors.local[3],
        selectors.local[4],
        selectors.local[5],
        selectors.local[6],
        selectors.local[7],
        selectors.local[8],
    ];
    let even_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i]));
    let odd_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i + 1]));
    let int_even = qm31_m31_dot(&int_w, &even_c);
    let int_odd = qm31_m31_dot(&int_w, &odd_c);
    let internal = internal_round_f(internal_round_f(openings.z, int_even), int_odd);

    let prepared_weights = [
        Prepared::new(leading_low),
        Prepared::new(full_low),
        Prepared::new(internal_low),
    ];
    let prepared_block = Prepared::new(selectors.block);

    core::array::from_fn(|group| {
        let s = 4 * group;
        let target = qm31_pack_base4(&openings.succ_z[s..s + 4]);
        let int_p = qm31_pack_base4(&internal[s..s + 4]);
        prepared_block.mul(qm31_sum_products3_prepared(
            &prepared_weights,
            &[
                target.sub(leading[group]),
                target.sub(full[group]),
                target.sub(int_p),
            ],
        ))
    })
}

pub fn successor_point_f(point: &[F; 10]) -> [F; 10] {
    let mut successor = *point;
    let mut carry = F::ONE;
    let mut coord = 10;
    while coord > 0 {
        coord -= 1;
        let bit = point[coord];
        let bc = bit.mul(carry);
        successor[coord] = bit.add(carry).sub(bc.add(bc));
        carry = bc;
    }
    successor
}

pub fn xor12_point_f(point: &[F; 10]) -> [F; 10] {
    let mut shifted = *point;
    shifted[7] = F::ONE.sub(shifted[7]);
    shifted[6] = F::ONE.sub(shifted[6]);
    shifted
}
'''

COPY_HELPER_F5_APPENDIX = r'''
#[cfg(not(target_os = "solana"))]
pub mod host_helper {
    use super::super::f5_field::{Quintic as F, M31};
    use super::super::pair_forest_trace::{
        build_pool_v1_pair_forest_copy_registry_v1, PoolV1PairForestTraceV1,
    };
    use super::super::pair_trace::{
        PoolV1PairCopyTupleV1, PoolV1PairTraceBankV1, PoolV1PairTraceErrorV1,
        PoolV1PairTraceVariantV1, PoolV1PairTupleLimbV1, PoolV1PairCopyWeightV1,
    };
    use alloc::{vec, vec::Vec};

    #[derive(Clone, Copy)]
    struct CopyLogUpRowF {
        producer_values: [F; 2],
        producer_weights: [M31; 2],
        consumer_values: [F; 2],
        consumer_weights: [M31; 2],
    }

    fn copy_weight_f(
        weight: PoolV1PairCopyWeightV1,
        append_index: u64,
        variant: PoolV1PairTraceVariantV1,
    ) -> M31 {
        match weight {
            PoolV1PairCopyWeightV1::One => M31::ONE,
            PoolV1PairCopyWeightV1::PrivateTransferOnly => {
                M31(u32::from(variant == PoolV1PairTraceVariantV1::PrivateTransfer))
            }
            PoolV1PairCopyWeightV1::WithdrawalOnly => {
                M31(u32::from(variant == PoolV1PairTraceVariantV1::Withdrawal))
            }
            PoolV1PairCopyWeightV1::AppendCurrentLeft { level } => {
                M31(1 - ((append_index >> level) & 1) as u32)
            }
            PoolV1PairCopyWeightV1::AppendCurrentRight { level } => {
                M31(((append_index >> level) & 1) as u32)
            }
        }
    }

    fn tuple_value_f(trace: &PoolV1PairForestTraceV1, tuple: PoolV1PairCopyTupleV1) -> [M31; 16] {
        let mut values = [M31::ZERO; 16];
        let mut index = 0usize;
        while index < 16 {
            values[index] = match tuple.limbs[index] {
                PoolV1PairTupleLimbV1::Zero => M31::ZERO,
                PoolV1PairTupleLimbV1::Cell { source, offset } => match source.bank {
                    PoolV1PairTraceBankV1::Stable => {
                        trace.stable.c1[source.cell.column as usize][source.cell.row as usize]
                            .add(offset)
                    }
                    PoolV1PairTraceBankV1::Late => {
                        trace.late[source.cell.column as usize][source.cell.row as usize]
                            .add(offset)
                    }
                },
            };
            index += 1;
        }
        values
    }

    fn compress_tagged_tuple_f(tag: M31, values: &[M31; 16], lambda: F) -> F {
        let mut compressed = F::from_m31(tag);
        let mut power = lambda;
        let mut i = 0;
        while i < 16 {
            compressed = compressed.add(power.mul_m31(values[i]));
            power = power.mul(lambda);
            i += 1;
        }
        compressed
    }

    fn term_total(chi: F, endpoint: F, weight: M31) -> F {
        match chi.sub(endpoint).try_inv() {
            Some(inv) => inv.mul_m31(weight),
            None => F::ZERO,
        }
    }

    /// Construct the single F-valued copy helper column `H` (1,024 entries; nonzero on
    /// active copy rows, zero on inactive rows) using total quotients matching `evaluate_with_selectors`.
    pub fn build_pool_v1_pair_forest_copy_helper_f5(
        trace: &PoolV1PairForestTraceV1,
        append_index: u64,
        lambda: F,
        chi: F,
    ) -> Result<Vec<F>, PoolV1PairTraceErrorV1> {
        let empty = CopyLogUpRowF {
            producer_values: [F::ZERO; 2],
            producer_weights: [M31::ZERO; 2],
            consumer_values: [F::ZERO; 2],
            consumer_weights: [M31::ZERO; 2],
        };
        let mut rows = vec![empty; 1024];
        let registry = build_pool_v1_pair_forest_copy_registry_v1()?;
        for link in &registry {
            let weight = copy_weight_f(link.weight, append_index, trace.variant);
            let p_row = &mut rows[link.producer.row as usize];
            let p_slot = if p_row.producer_weights[0] == M31::ZERO {
                0
            } else if p_row.producer_weights[1] == M31::ZERO {
                1
            } else {
                return Err(PoolV1PairTraceErrorV1::CopyLayout);
            };
            p_row.producer_values[p_slot] =
                compress_tagged_tuple_f(link.tag, &tuple_value_f(trace, link.producer), lambda);
            p_row.producer_weights[p_slot] = weight;

            let c_row = &mut rows[link.consumer.row as usize];
            let c_slot = if c_row.consumer_weights[0] == M31::ZERO {
                0
            } else if c_row.consumer_weights[1] == M31::ZERO {
                1
            } else {
                return Err(PoolV1PairTraceErrorV1::CopyLayout);
            };
            c_row.consumer_values[c_slot] =
                compress_tagged_tuple_f(link.tag, &tuple_value_f(trace, link.consumer), lambda);
            c_row.consumer_weights[c_slot] = weight;
        }
        let mut helper = Vec::with_capacity(1024);
        for row in &rows {
            let mut value = F::ZERO;
            if row.producer_weights[0] != M31::ZERO {
                value = value.add(term_total(chi, row.producer_values[0], row.producer_weights[0]));
            }
            if row.producer_weights[1] != M31::ZERO {
                value = value.add(term_total(chi, row.producer_values[1], row.producer_weights[1]));
            }
            if row.consumer_weights[0] != M31::ZERO {
                value = value.sub(term_total(chi, row.consumer_values[0], row.consumer_weights[0]));
            }
            if row.consumer_weights[1] != M31::ZERO {
                value = value.sub(term_total(chi, row.consumer_values[1], row.consumer_weights[1]));
            }
            helper.push(value);
        }
        Ok(helper)
    }
}
'''

TERMINAL_F5_TAIL = r'''
use super::f5_field::*;
use super::pair_forest_semantic_terminal::r0::Public;

#[inline(never)]
fn composition_f5(
    public: SemanticPublic<'_>,
    claims: &[[QM31; 28]; 3],
    point: &[QM31; 10],
    lambda: QM31,
    chi: QM31,
    theta: QM31,
) -> Result<(QM31, QM31, QM31), PoolV1PairForestSemanticTerminalErrorV1> {
    let invalid_amount = invalid_withdrawal_amount(public.withdrawal_amount);
    if invalid_amount || public.fee_amount >= crate::VALUE_LIMIT {
        return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidPublicAmount);
    }
    if super::payment_relation::validate_fee(public.fee_amount, &public.fee_payout_token_account).is_err() {
        return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidPublicAmount);
    }
    validate_transition(public)?;
    let openings = alloc::boxed::Box::new(StateOnlyPoseidonOpenings {
        z: claims[0][..16].try_into().unwrap(),
        succ_z: claims[1][..16].try_into().unwrap(),
        xor12_z: claims[2][..16].try_into().unwrap(),
    });
    let selectors = Selectors::boxed_at_point(point);
    let poseidon =
        evaluate_state_only_poseidon_oracle_projected(&openings, &poseidon_selectors(&selectors));
    let semantic = semantic_packed(public, &openings, &selectors);
    let h_z = claims[0][SELECTED_H1_COLUMN];
    let variant = copy_variant(public.variant);
    let append = public.transition.live_snapshot.next_pair_index;
    let copy = super::f5_copy::evaluate_with_selectors(
        &openings.z,
        h_z,
        &selectors,
        lambda,
        chi,
        append,
        variant,
    );
    let mut composition = copy.residual;
    let mut index = semantic.len();
    while index > 0 {
        index -= 1;
        composition = composition.mul_add(theta, semantic[index]);
    }
    let mut index = poseidon.len();
    while index > 0 {
        index -= 1;
        composition = composition.mul_add(theta, poseidon[index]);
    }
    Ok((composition, h_z, copy.active))
}

impl Public<'_> {
    #[inline(never)]
    pub fn terminal_f5(
        self,
        claims: &[[QM31; 28]; 3],
        alpha: &[QM31; 10],
        wide: &[QM31; 15],
    ) -> Result<QM31, PoolV1PairForestSemanticTerminalErrorV1> {
        let public = match self {
            Self::Transfer(p, t) => private_public(p, t),
            Self::Withdrawal(p, t) => withdrawal_public(p, t),
        };
        let (composition, h, active) =
            composition_f5(public, claims, alpha, wide[13], wide[14], wide[12])?;
        let eq = equality_value(&core::array::from_fn(|i| wide[i]), alpha);
        let mu = wide[10];
        let coefficient = mu.add(mu.square().mul(QM31::ONE.sub(active)));
        Ok(eq.mul(composition).add(coefficient.mul(h)))
    }
}
'''


def main() -> None:
    pool_v1 = Path("crates/aspis-statement/src/pool_v1")
    (pool_v1 / "f5_field.rs").write_text(F5_FIELD_RS)
    (pool_v1 / "f5_poseidon.rs").write_text(F5_POSEIDON_RS)

    # Port f5_copy.rs from OPENING2 point_copy.rs
    copy_src = (pool_v1 / "point_copy.rs").read_text()
    copy_src = copy_src.replace("use super::point_field::*;", "use super::f5_field::*;")
    copy_src = copy_src.replace(
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_qm31(K::from_cm31(CM31::from_m31(value)))\n}",
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_m31(value)\n}",
    )
    test_pos = copy_src.index("#[cfg(test)]\nmod tests {")
    tail_pos = copy_src.index(
        '#[cfg(feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit")]\n#[inline(never)]\nfn prepare_both('
    )
    copy_src = copy_src[:test_pos] + copy_src[tail_pos:]
    copy_src = copy_src.replace("pub(crate) struct Selectors", "pub struct Selectors")
    copy_src = copy_src.replace("pub(crate) high:", "pub high:")
    copy_src = copy_src.replace("pub(crate) low:", "pub low:")
    copy_src = copy_src.replace("pub(crate) fn boxed_at_point", "pub fn boxed_at_point")
    copy_src = copy_src.replace("pub(crate) fn row(", "pub fn row(")
    copy_src = copy_src.replace("pub(crate) fn evaluate_with_selectors", "pub fn evaluate_with_selectors")
    copy_src = copy_src + COPY_HELPER_F5_APPENDIX
    (pool_v1 / "f5_copy.rs").write_text(copy_src)

    # Port f5_terminal.rs from OPENING2 point_terminal.rs
    term_src = (pool_v1 / "point_terminal.rs").read_text()
    term_src = term_src.replace("pool_v1::point_poseidon::", "pool_v1::f5_poseidon::")
    term_src = term_src.replace("point_copy::", "f5_copy::")
    term_src = term_src.replace("super::point_copy::", "super::f5_copy::")
    term_src = term_src.replace("use super::point_field::*;", "use super::f5_field::*;")
    term_src = term_src.replace(
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_qm31(K::from_cm31(CM31::from_m31(value)))\n}",
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_m31(value)\n}",
    )
    # Remove composition_pair and old Public::terminal_point, keeping all semantic_packed & helpers intact.
    comp_pos = term_src.index("fn composition_pair(")
    priv_pos = term_src.index("fn private_public<")
    end_pos = term_src.index("use super::f5_field::*;")
    pp_pos = term_src.index("#[inline(never)]\nfn path_packed(")
    chk_pos = term_src.index('#[cfg(not(target_os="solana"))]\npub fn opening2_algebra_check()')
    head = term_src[:comp_pos] + term_src[priv_pos:end_pos]
    # Remove unused selected_claim (for 29-col array), keeping copy_variant/equality_value/invalid_withdrawal_amount
    sc_pos = head.index("fn selected_claim(")
    sc_end = head.index("#[inline(never)]\nfn copy_variant(")
    head = head[:sc_pos] + head[sc_end:]
    packed_helpers = term_src[pp_pos:chk_pos]
    (pool_v1 / "f5_terminal.rs").write_text(head + "\n" + TERMINAL_F5_TAIL + "\n" + packed_helpers)

    # Export from pool_v1/mod.rs
    mod_rs = pool_v1 / "mod.rs"
    s = mod_rs.read_text()
    anchor = '#[cfg(feature="r0")] pub mod point_terminal;'
    assert s.count(anchor) == 1
    s = s.replace(
        anchor,
        anchor
        + '\n#[cfg(feature="r0")] pub mod f5_field;'
        + '\n#[cfg(feature="r0")] pub mod f5_poseidon;'
        + '\n#[cfg(feature="r0")] pub mod f5_copy;'
        + '\n#[cfg(feature="r0")] pub mod f5_terminal;',
        1,
    )
    mod_rs.write_text(s)
    print("Applied f5_statement.py cleanly.")


if __name__ == "__main__":
    main()
