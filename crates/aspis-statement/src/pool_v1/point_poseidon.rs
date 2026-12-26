#![allow(dead_code,unused_imports)]
use super::point_field::*;
use crate::poseidon2::{
    EXTERNAL_FINAL, EXTERNAL_INITIAL, INTERNAL,
    POSEIDON2_WIDTH, RATE,
}; #[cfg(test)] use crate::poseidon2::{trace_round_constant, trace_round_descriptor};

pub const STATE_ONLY_POSEIDON_COLUMNS: usize = POSEIDON2_WIDTH;
pub const STATE_ONLY_POSEIDON_PACKED_LANES: usize = POSEIDON2_WIDTH / 4;
pub const STATE_ONLY_POSEIDON_ACTIVE_LOCAL_ROWS: usize = 11;
pub const STATE_ONLY_POSEIDON_FINAL_LOCAL_ROW: usize = 11;
pub const STATE_ONLY_POSEIDON_ABSORPTION_LOCAL_ROW: usize = 12;
pub const STATE_ONLY_POSEIDON_BLOCK_ROWS: usize = 16;
pub const STATE_ONLY_POSEIDON_BLOCKS: usize = 49;
pub const STATE_ONLY_POSEIDON_TRACE_ROWS: usize = 1 << 10;

/// The oracle has degree at most 26 in any one sumcheck variable: two
/// consecutive fifth-power rounds contribute 25 and the active-row selector
/// contributes one.  Multiplication by the outer zerocheck equality factor
/// gives the candidate statement's conservative degree-27 bound.
pub const STATE_ONLY_POSEIDON_ORACLE_INDIVIDUAL_DEGREE: usize = 26;
pub const STATE_ONLY_POSEIDON_ZEROCHECK_INDIVIDUAL_DEGREE: usize = 27;

const _: () = assert!(STATE_ONLY_POSEIDON_COLUMNS == 16);
const _: () = assert!(STATE_ONLY_POSEIDON_PACKED_LANES == 4);

/// The three independently PCS-bound evaluations consumed by the oracle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateOnlyPoseidonOpenings {
    pub z: [QM31; STATE_ONLY_POSEIDON_COLUMNS],
    pub succ_z: [QM31; STATE_ONLY_POSEIDON_COLUMNS],
    pub xor12_z: [QM31; STATE_ONLY_POSEIDON_COLUMNS],
}

/// Verifier-preprocessed row selectors for the state-only layout.
///
/// `block` is the MLE of high-index values `0..49`, while `local` contains
/// the sixteen low-nibble equality polynomials.  Poseidon constants are
/// interpolated with `local` before either round is evaluated, matching the
/// preprocessed-selector representative used by the current v4 statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateOnlyPoseidonSelectors {
    pub block: QM31,
    pub local: [QM31; STATE_ONLY_POSEIDON_BLOCK_ROWS],
}

impl StateOnlyPoseidonSelectors {
    fn expand<const N: usize>(coordinates: &[QM31]) -> [QM31; N] {
        debug_assert_eq!(N, 1usize << coordinates.len());
        let mut weights = [QM31::ZERO; N];
        weights[0] = QM31::ONE;
        let mut len = 1usize;
        for coordinate in coordinates {
            let prepared = PreparedQm31Multiplier::new(*coordinate);
            for index in (0..len).rev() {
                let parent = weights[index];
                let right = prepared.mul(parent);
                weights[2 * index] = parent.sub(right);
                weights[2 * index + 1] = right;
            }
            len *= 2;
        }
        weights
    }

    pub fn at_point(point: &[QM31; 10]) -> Self {
        let high = Self::expand::<64>(&point[..6]);
        let block = high[..STATE_ONLY_POSEIDON_BLOCKS]
            .iter()
            .copied()
            .fold(QM31::ZERO, QM31::add);
        Self {
            block,
            local: Self::expand(&point[6..]),
        }
    }
}

/// Polynomial binary increment, with overflow discarded modulo 1024.
/// Boolean row `r` maps to `(r + 1) mod 1024`.
pub fn successor_point(point: &[QM31; 10]) -> [QM31; 10] {
    let mut successor = *point;
    let mut carry = QM31::ONE;
    for coordinate in (0..point.len()).rev() {
        let bit = point[coordinate];
        let bit_and_carry = bit.mul(carry);
        successor[coordinate] = bit.add(carry).sub(bit_and_carry.add(bit_and_carry));
        carry = bit_and_carry;
    }
    successor
}

/// Toggle low row-index bits two and three.  On Boolean points this maps a
/// block's local row zero to local row twelve, where its absorption lives.
pub fn xor12_point(point: &[QM31; 10]) -> [QM31; 10] {
    let mut shifted = *point;
    for bit in [2usize, 3] {
        let coordinate = point.len() - 1 - bit;
        shifted[coordinate] = QM31::ONE.sub(shifted[coordinate]);
    }
    shifted
}

#[inline(always)]
fn lift(value: M31) -> QM31 {
    QM31::from_qm31(K::from_cm31(CM31::from_m31(value)))
}

#[inline(always)]
fn pow5(value: QM31) -> QM31 {
    let square = value.square();
    square.square().mul(value)
}

#[inline(always)]
fn linear(state:&mut [QM31;16], apply:fn(&mut [K;16])) {
    let mut a=state.map(|x|x.c0());
    let mut b=state.map(|x|x.c1());
    apply(&mut a);
    apply(&mut b);
    *state=core::array::from_fn(|i|QM31::new(a[i],b[i]));
}
fn external_linear_lazy(state:&mut [QM31;16]) {linear(state,crate::state_only_poseidon::external_linear_lazy)}
fn internal_linear_lazy(state:&mut [QM31;16]) {linear(state,crate::state_only_poseidon::internal_linear_lazy)}
fn external_linear_packed(state:[QM31;16])->[QM31;4] {
    use crate::state_only_poseidon::external_linear_packed as f;
    let a=f(state.map(|x|x.c0()));
    let b=f(state.map(|x|x.c1()));
    core::array::from_fn(|i|QM31::new(a[i],b[i]))
}
fn full_round(
    mut state: [QM31; POSEIDON2_WIDTH],
    constants: [QM31; POSEIDON2_WIDTH],
) -> [QM31; POSEIDON2_WIDTH] {
    for lane in 0..POSEIDON2_WIDTH {
        state[lane] = pow5(state[lane].add(constants[lane]));
    }
    external_linear_lazy(&mut state);
    state
}

/// Full round whose constants are pinned base-field values. Only c0.a changes
/// during the addition, avoiding three zero-limb additions per lane in the
/// two fixed leading rounds.
#[inline(never)]
fn full_round_m31_constants(
    mut state: [QM31; POSEIDON2_WIDTH],
    constants: [u32; POSEIDON2_WIDTH],
) -> [QM31; POSEIDON2_WIDTH] {
    for lane in 0..POSEIDON2_WIDTH {
        state[lane] = state[lane].add(lift(M31(constants[lane])));
        state[lane] = pow5(state[lane]);
    }
    external_linear_lazy(&mut state);
    state
}

#[inline(never)]
fn full_round_packed(
    mut state: [QM31; POSEIDON2_WIDTH],
    constants: [QM31; POSEIDON2_WIDTH],
) -> [QM31; STATE_ONLY_POSEIDON_PACKED_LANES] {
    for lane in 0..POSEIDON2_WIDTH {
        state[lane] = pow5(state[lane].add(constants[lane]));
    }
    external_linear_packed(state)
}

#[inline(never)]
fn full_round_m31_constants_packed(
    mut state: [QM31; POSEIDON2_WIDTH],
    constants: [u32; POSEIDON2_WIDTH],
) -> [QM31; STATE_ONLY_POSEIDON_PACKED_LANES] {
    for lane in 0..POSEIDON2_WIDTH {
        state[lane] = state[lane].add(lift(M31(constants[lane])));
        state[lane] = pow5(state[lane]);
    }
    external_linear_packed(state)
}

#[inline(never)]
fn internal_round(mut state: [QM31; POSEIDON2_WIDTH], constant: QM31) -> [QM31; 16] {
    state[0] = pow5(state[0].add(constant));
    internal_linear_lazy(&mut state);
    state
}

fn leading_pair(openings: &StateOnlyPoseidonOpenings) -> [QM31; POSEIDON2_WIDTH] {
    let mut state = openings.z;
    for lane in 0..RATE {
        state[lane] = state[lane].add(openings.xor12_z[lane]);
    }
    external_linear_lazy(&mut state);
    full_round_m31_constants(
        full_round_m31_constants(state, EXTERNAL_INITIAL[0]),
        EXTERNAL_INITIAL[1],
    )
}

fn leading_pair_packed(
    openings: &StateOnlyPoseidonOpenings,
) -> [QM31; STATE_ONLY_POSEIDON_PACKED_LANES] {
    let mut state = openings.z;
    for lane in 0..RATE {
        state[lane] = state[lane].add(openings.xor12_z[lane]);
    }
    external_linear_lazy(&mut state);
    full_round_m31_constants_packed(
        full_round_m31_constants(state, EXTERNAL_INITIAL[0]),
        EXTERNAL_INITIAL[1],
    )
}

#[inline(always)]
fn interpolate_three_constant_columns(w:[QM31;3],a:[u32;16],b:[u32;16],c:[u32;16])->[QM31;16] {
    use crate::state_only_poseidon::interpolate_three_constant_columns as f;
    let lo=f(w.map(|x|x.c0()),a,b,c);
    let hi=f(w.map(|x|x.c1()),a,b,c);
    core::array::from_fn(|i|QM31::new(lo[i],hi[i]))
}
fn interpolated_full_pair(
    state: [QM31; POSEIDON2_WIDTH],
    local: &[QM31; 16],
) -> [QM31; POSEIDON2_WIDTH] {
    let weights = [local[1], local[9], local[10]];
    let even = interpolate_three_constant_columns(
        weights,
        EXTERNAL_INITIAL[2],
        EXTERNAL_FINAL[0],
        EXTERNAL_FINAL[2],
    );
    let odd = interpolate_three_constant_columns(
        weights,
        EXTERNAL_INITIAL[3],
        EXTERNAL_FINAL[1],
        EXTERNAL_FINAL[3],
    );
    full_round(full_round(state, even), odd)
}

fn interpolated_full_pair_packed(
    state: [QM31; POSEIDON2_WIDTH],
    local: &[QM31; 16],
) -> [QM31; STATE_ONLY_POSEIDON_PACKED_LANES] {
    let weights = [local[1], local[9], local[10]];
    let even = interpolate_three_constant_columns(
        weights,
        EXTERNAL_INITIAL[2],
        EXTERNAL_FINAL[0],
        EXTERNAL_FINAL[2],
    );
    let odd = interpolate_three_constant_columns(
        weights,
        EXTERNAL_INITIAL[3],
        EXTERNAL_FINAL[1],
        EXTERNAL_FINAL[3],
    );
    full_round_packed(full_round(state, even), odd)
}

fn interpolated_internal_pair(
    state: [QM31; POSEIDON2_WIDTH],
    local: &[QM31; 16],
) -> [QM31; POSEIDON2_WIDTH] {
    const ROWS: [usize; 7] = [2, 3, 4, 5, 6, 7, 8];
    let weights: [QM31; 7] = core::array::from_fn(|i| local[ROWS[i]]);
    let even_constants: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * (ROWS[i] - 2)]));
    let odd_constants: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * (ROWS[i] - 2) + 1]));
    let even = qm31_m31_dot(&weights, &even_constants);
    let odd = qm31_m31_dot(&weights, &odd_constants);
    internal_round(internal_round(state, even), odd)
}

/// Evaluate the four injectively packed successor-state constraints.
///
/// On an active Boolean row the result is zero exactly when the state at
/// `succ(z)` is the output of the row's two pinned Poseidon rounds (including
/// row zero's absorption and leading external layer).  No intermediate-round
/// state is constrained or committed.
#[inline(never)]
pub fn evaluate_state_only_poseidon_oracle(
    openings: &StateOnlyPoseidonOpenings,
    selectors: &StateOnlyPoseidonSelectors,
) -> [QM31; STATE_ONLY_POSEIDON_PACKED_LANES] {
    let leading_low = selectors.local[0];
    let full_low = [1usize, 9, 10]
        .into_iter()
        .fold(QM31::ZERO, |sum, row| sum.add(selectors.local[row]));
    let internal_low = (2usize..=8).fold(QM31::ZERO, |sum, row| sum.add(selectors.local[row]));
    let active_low = leading_low.add(full_low).add(internal_low);

    let leading = boxed_leading_pair(openings);
    let full = interpolated_full_pair(openings.z, &selectors.local);
    let internal = interpolated_internal_pair(openings.z, &selectors.local);
    let weights = [
        active_low,
        leading_low.neg(),
        full_low.neg(),
        internal_low.neg(),
    ];

    core::array::from_fn(|group| {
        let start = 4 * group;
        let target = qm31_pack_base4(&openings.succ_z[start..start + 4]);
        let leading = qm31_pack_base4(&leading[start..start + 4]);
        let full = qm31_pack_base4(&full[start..start + 4]);
        let internal = qm31_pack_base4(&internal[start..start + 4]);
        selectors.block.mul(qm31_sum_products4(
            [target, leading, full, internal],
            weights,
        ))
    })
}

/// Exact packed-projection implementation of [`evaluate_state_only_poseidon_oracle`].
///
/// Only the two full/full branches benefit: their second external layer is
/// consumed through its four packed adjoint functionals.  The internal branch
/// remains on the original path because a generic adjoint there would replace
/// additions by sixteen extension-field products.
#[inline(never)]
pub fn evaluate_state_only_poseidon_oracle_projected(
    openings: &StateOnlyPoseidonOpenings,
    selectors: &StateOnlyPoseidonSelectors,
) -> [QM31; STATE_ONLY_POSEIDON_PACKED_LANES] {
    let leading_low = selectors.local[0];
    let full_low = QM31::ZERO
        .add(selectors.local[1]).add(selectors.local[9])
        .add(selectors.local[10]);
    let internal_low = QM31::ZERO.add(selectors.local[2]).add(selectors.local[3]).add(selectors.local[4]).add(selectors.local[5]).add(selectors.local[6]).add(selectors.local[7]).add(selectors.local[8]);
    let leading = leading_pair_packed(openings);
    let full = interpolated_full_pair_packed(openings.z, &selectors.local);
    let internal = interpolated_internal_pair(openings.z, &selectors.local);
    let prepared_weights = [
        PreparedQm31Multiplier::new(leading_low),
        PreparedQm31Multiplier::new(full_low),
        PreparedQm31Multiplier::new(internal_low),
    ];
    let prepared_block = PreparedQm31Multiplier::new(selectors.block);

    core::array::from_fn(|group| {
        let start = 4 * group;
        let target = qm31_pack_base4(&openings.succ_z[start..start + 4]);
        let internal = qm31_pack_base4(&internal[start..start + 4]);
        // `active_low = leading_low + full_low + internal_low`, so the
        // four-product residual is exactly three weighted differences. This
        // removes one QM31 product per packed group without changing the
        // polynomial or its selector basis.
        prepared_block.mul(qm31_sum_products3_prepared(
            &prepared_weights,
            &[
                target.sub(leading[group]),
                target.sub(full[group]),
                target.sub(internal),
            ],
        ))
    })
}


#[inline(never)]
fn boxed_leading_pair(openings:&StateOnlyPoseidonOpenings)->alloc::boxed::Box<[QM31;16]> {
    alloc::boxed::Box::new(leading_pair(openings))
}
