#![allow(dead_code, unused_imports)]
//! Width-24 Plonky3 0.6.1 Poseidon2 AIR terminal in native F = M31[X]/(X^5 - X - 6).
//!
//! 30 rounds (R_F = 8, R_P = 22) packed into 11 transitions per 16-row block:
//!   row 0:     leading 2 full rounds (rate-14 absorption from xor12_z[0..14])
//!   row 1:     2 full rounds (EXTERNAL_INITIAL_24[2..4])
//!   rows 2..5: 4 quad-partial rows (4 partial rounds/row using aux[0..3], degree 5!)
//!   rows 6..8: 3 double-partial rows (2 partial rounds/row, degree 25)
//!   rows 9..10: 4 final full rounds (EXTERNAL_FINAL_24[0..4])
//!   row 11:    final output; row 12: absorption input.
//!
//! Split into `#[inline(never)]` helpers to keep every SBF stack frame < 1.5 KiB.

use super::f5_field::{
    qm31_m31_dot, qm31_pack_base4, qm31_sum_products4, red1, red_u64, Prepared, Quintic as F, M31,
    P_U64,
};
use crate::poseidon24::{
    EXTERNAL_FINAL_24, EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24, POSEIDON24_RATE,
};

pub const POSEIDON24_PACKED_LANES: usize = 7; // 6 state packed lanes + 1 aux packed lane

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24QuadOpeningsF {
    pub z: [F; 24],
    pub succ_z: [F; 24],
    pub xor12_z: [F; 24],
    pub aux: [F; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24SelectorsF {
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
pub fn external_linear_lazy_24_f(state: &mut [F; 24]) {
    // Fused Plonky3 8-add MDS-4 + column-sum pass with single final red1
    // (each raw entry <= 7*(P-1), sums <= 42*(P-1), total <= 49*(P-1) << P*2^31).
    let mut raw = [[0u64; 5]; 24];
    let mut sums = [[0u64; 5]; 4];
    let mut g = 0;
    while g < 6 {
        let s = 4 * g;
        let i0 = state[s].0;
        let i1 = state[s + 1].0;
        let i2 = state[s + 2].0;
        let i3 = state[s + 3].0;
        let mut l = 0;
        while l < 5 {
            let a = i0[l] as u64;
            let b = i1[l] as u64;
            let c = i2[l] as u64;
            let d = i3[l] as u64;
            let t01 = a + b;
            let t23 = c + d;
            let t0123 = t01 + t23;
            let t01123 = t0123 + b;
            let t01233 = t0123 + d;
            let r0 = t01123 + t01;
            let r1 = t01123 + 2 * c;
            let r2 = t01233 + t23;
            let r3 = t01233 + 2 * a;
            raw[s][l] = r0;
            raw[s + 1][l] = r1;
            raw[s + 2][l] = r2;
            raw[s + 3][l] = r3;
            sums[0][l] += r0;
            sums[1][l] += r1;
            sums[2][l] += r2;
            sums[3][l] += r3;
            l += 1;
        }
        g += 1;
    }
    let mut idx = 0;
    while idx < 24 {
        let c = idx & 3;
        let r = raw[idx];
        let sc = sums[c];
        state[idx] = F([
            red1(r[0] + sc[0]),
            red1(r[1] + sc[1]),
            red1(r[2] + sc[2]),
            red1(r[3] + sc[3]),
            red1(r[4] + sc[4]),
        ]);
        idx += 1;
    }
}

#[inline(never)]
fn external_linear_packed_24_f(state: &mut [F; 24]) -> [F; 6] {
    external_linear_lazy_24_f(state);
    core::array::from_fn(|g| qm31_pack_base4(&state[4 * g..4 * g + 4]))
}

#[inline(never)]
pub fn internal_linear_lazy_24_f(state: &mut [F; 24]) {
    let mut sums = [0u64; 5];
    let mut lane = 0;
    while lane < 24 {
        let x = state[lane].0;
        sums[0] += x[0] as u64;
        sums[1] += x[1] as u64;
        sums[2] += x[2] as u64;
        sums[3] += x[3] as u64;
        sums[4] += x[4] as u64;
        lane += 1;
    }
    let s0 = state[0].0;
    let mut out0 = [0u32; 5];
    // Max shift in INTERNAL_SHIFTS_24 is 22, so sums[l] + (cur[l] << sh) <= (2^22 + 24)*(P - 1) << P * 2^31.
    out0[0] = red1(sums[0] + 2 * P_U64 - 2 * (s0[0] as u64));
    out0[1] = red1(sums[1] + 2 * P_U64 - 2 * (s0[1] as u64));
    out0[2] = red1(sums[2] + 2 * P_U64 - 2 * (s0[2] as u64));
    out0[3] = red1(sums[3] + 2 * P_U64 - 2 * (s0[3] as u64));
    out0[4] = red1(sums[4] + 2 * P_U64 - 2 * (s0[4] as u64));
    state[0] = F(out0);
    let mut lane = 1;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        let cur = state[lane].0;
        state[lane] = F([
            red1(sums[0] + ((cur[0] as u64) << sh)),
            red1(sums[1] + ((cur[1] as u64) << sh)),
            red1(sums[2] + ((cur[2] as u64) << sh)),
            red1(sums[3] + ((cur[3] as u64) << sh)),
            red1(sums[4] + ((cur[4] as u64) << sh)),
        ]);
        lane += 1;
    }
}

#[inline(never)]
fn eval_leading_24_f(z: &[F; 24], xor12_z: &[F; 24]) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0;
    while lane < POSEIDON24_RATE {
        st[lane] = st[lane].add(xor12_z[lane]);
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        st[lane] = st[lane].add_m31(EXTERNAL_INITIAL_24[0][lane]).pow5();
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        st[lane] = st[lane].add_m31(EXTERNAL_INITIAL_24[1][lane]).pow5();
        lane += 1;
    }
    external_linear_packed_24_f(&mut st)
}

#[inline(always)]
fn add_dot3_m31(base: F, w: &[F; 3], c0: u32, c1: u32, c2: u32) -> F {
    let (m0, m1, m2) = (c0 as u64, c1 as u64, c2 as u64);
    F([
        red_u64(base.0[0] as u64 + w[0].0[0] as u64 * m0 + w[1].0[0] as u64 * m1 + w[2].0[0] as u64 * m2),
        red_u64(base.0[1] as u64 + w[0].0[1] as u64 * m0 + w[1].0[1] as u64 * m1 + w[2].0[1] as u64 * m2),
        red_u64(base.0[2] as u64 + w[0].0[2] as u64 * m0 + w[1].0[2] as u64 * m1 + w[2].0[2] as u64 * m2),
        red_u64(base.0[3] as u64 + w[0].0[3] as u64 * m0 + w[1].0[3] as u64 * m1 + w[2].0[3] as u64 * m2),
        red_u64(base.0[4] as u64 + w[0].0[4] as u64 * m0 + w[1].0[4] as u64 * m1 + w[2].0[4] as u64 * m2),
    ])
}

#[inline(never)]
fn eval_full_24_f(z: &[F; 24], full_w: [F; 3]) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0;
    while lane < 24 {
        st[lane] = add_dot3_m31(
            st[lane],
            &full_w,
            EXTERNAL_INITIAL_24[2][lane],
            EXTERNAL_FINAL_24[0][lane],
            EXTERNAL_FINAL_24[2][lane],
        )
        .pow5();
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        st[lane] = add_dot3_m31(
            st[lane],
            &full_w,
            EXTERNAL_INITIAL_24[3][lane],
            EXTERNAL_FINAL_24[1][lane],
            EXTERNAL_FINAL_24[3][lane],
        )
        .pow5();
        lane += 1;
    }
    external_linear_packed_24_f(&mut st)
}

/// Four partial rounds per row (rows 2..=5) using committed witnesses `aux = [u1, u2, u3]`.
/// Degree in every variable is <= 5. Returns `(packed_state[6], packed_aux_residual)`.
#[inline(never)]
fn eval_quad_24_f(z: &[F; 24], aux: [F; 3], quad_w: [F; 4]) -> ([F; 6], F) {
    let c0 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[0]),
            M31(INTERNAL_24[4]),
            M31(INTERNAL_24[8]),
            M31(INTERNAL_24[12]),
        ],
    );
    let c1 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[1]),
            M31(INTERNAL_24[5]),
            M31(INTERNAL_24[9]),
            M31(INTERNAL_24[13]),
        ],
    );
    let c2 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[2]),
            M31(INTERNAL_24[6]),
            M31(INTERNAL_24[10]),
            M31(INTERNAL_24[14]),
        ],
    );
    let c3 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[3]),
            M31(INTERNAL_24[7]),
            M31(INTERNAL_24[11]),
            M31(INTERNAL_24[15]),
        ],
    );

    let mut st = *z;
    // Partial round 1 (degree 5 in z)
    st[0] = st[0].add(c0).pow5();
    internal_linear_lazy_24_f(&mut st);
    let r_u1 = aux[0].sub(st[0]);

    // Partial round 2: feed committed u1 into S-box (degree 5 in u1; st[1..24] stays degree 5)
    st[0] = aux[0].add(c1).pow5();
    internal_linear_lazy_24_f(&mut st);
    let r_u2 = aux[1].sub(st[0]);

    // Partial round 3: feed committed u2 into S-box (degree 5)
    st[0] = aux[1].add(c2).pow5();
    internal_linear_lazy_24_f(&mut st);
    let r_u3 = aux[2].sub(st[0]);

    // Partial round 4: feed committed u3 into S-box (degree 5)
    st[0] = aux[2].add(c3).pow5();
    internal_linear_lazy_24_f(&mut st);

    let packed_state: [F; 6] = core::array::from_fn(|g| qm31_pack_base4(&st[4 * g..4 * g + 4]));
    let packed_aux = qm31_pack_base4(&[r_u1, r_u2, r_u3, F::ZERO]);
    (packed_state, packed_aux)
}

#[inline(never)]
fn eval_double_24_f(z: &[F; 24], double_w: [F; 3]) -> [F; 6] {
    let c_even = qm31_m31_dot(
        &double_w,
        &[
            M31(INTERNAL_24[16]),
            M31(INTERNAL_24[18]),
            M31(INTERNAL_24[20]),
        ],
    );
    let c_odd = qm31_m31_dot(
        &double_w,
        &[
            M31(INTERNAL_24[17]),
            M31(INTERNAL_24[19]),
            M31(INTERNAL_24[21]),
        ],
    );
    let mut st = *z;
    st[0] = st[0].add(c_even).pow5();
    internal_linear_lazy_24_f(&mut st);
    st[0] = st[0].add(c_odd).pow5();
    internal_linear_lazy_24_f(&mut st);
    core::array::from_fn(|g| qm31_pack_base4(&st[4 * g..4 * g + 4]))
}

#[inline(never)]
pub fn evaluate_poseidon24_quad_f(
    openings: &Poseidon24QuadOpeningsF,
    selectors: &Poseidon24SelectorsF,
) -> [F; POSEIDON24_PACKED_LANES] {
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1]
        .add(selectors.local[9])
        .add(selectors.local[10]);
    let quad_low = selectors.local[2]
        .add(selectors.local[3])
        .add(selectors.local[4])
        .add(selectors.local[5]);
    let double_low = selectors.local[6]
        .add(selectors.local[7])
        .add(selectors.local[8]);

    let leading = eval_leading_24_f(&openings.z, &openings.xor12_z);
    let full = eval_full_24_f(
        &openings.z,
        [selectors.local[1], selectors.local[9], selectors.local[10]],
    );
    let (quad, quad_aux) = eval_quad_24_f(
        &openings.z,
        openings.aux,
        [
            selectors.local[2],
            selectors.local[3],
            selectors.local[4],
            selectors.local[5],
        ],
    );
    let dbl = eval_double_24_f(
        &openings.z,
        [selectors.local[6], selectors.local[7], selectors.local[8]],
    );

    let weights = [leading_low, full_low, quad_low, double_low];
    let blk = Prepared::new(selectors.block);

    let mut out = [F::ZERO; POSEIDON24_PACKED_LANES];
    let mut g = 0;
    while g < 6 {
        let s = 4 * g;
        let target = qm31_pack_base4(&openings.succ_z[s..s + 4]);
        out[g] = blk.mul(qm31_sum_products4(
            weights,
            [
                target.sub(leading[g]),
                target.sub(full[g]),
                target.sub(quad[g]),
                target.sub(dbl[g]),
            ],
        ));
        g += 1;
    }
    out[6] = blk.mul(quad_low.mul(quad_aux));
    out
}
