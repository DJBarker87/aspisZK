#![allow(dead_code, unused_imports)]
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
