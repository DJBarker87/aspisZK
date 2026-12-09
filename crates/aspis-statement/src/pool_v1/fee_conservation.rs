//! Version-2 integer conservation extension. No extracted writer copy is changed.
//! At value-aux row +6, the existing copied partial is input - first output.
//! Its new 30-bit decomposition occupies unused cells: +6 columns 3..13,
//! +7 columns 2..16, +10 columns 10..16 (output occupancy uses only 0..10).
//! Thus partial and change+fee are both < p; the two conservation equalities
//! are integer equalities, and imply fee <= input. Public fee must be < 2^30.
use alloc::vec::Vec;
use aspis_core::field::{M31, QM31};
use crate::state_only_poseidon::StateOnlyPoseidonOpenings;

pub(super) fn write_partial_bits(columns: &mut [Vec<M31>; 16], base: usize) {
    let partial = columns[2][base + 6].0;
    for bit in 0..30 {
        write_partial_bit(columns, base, bit, partial);
    }
}

fn write_partial_bit(columns: &mut [Vec<M31>; 16], base: usize, bit: usize, partial: u32) {
    let (row, column) = partial_bit_cell(base, bit);
    columns[column][row] = M31((partial >> (bit as u32)) & 1);
}

pub(super) fn partial_range(openings: &StateOnlyPoseidonOpenings) -> [QM31; 31] {
    let mut residuals = [QM31::ZERO; 31];
    let mut reconstructed = QM31::ZERO;
    for bit in 0..30 {
        let value = if bit < 10 { openings.z[3 + bit] }
            else if bit < 24 { openings.succ_z[2 + bit - 10] }
            else { openings.xor12_z[10 + bit - 24] };
        residuals[bit] = value.square().sub(value);
        reconstructed = reconstructed.add(value.mul_m31(M31(1u32 << (bit as u32))));
    }
    residuals[30] = openings.z[2].sub(reconstructed);
    residuals
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use aspis_core::field::P;
    fn lift(v: M31) -> QM31 { QM31::from_cm31(aspis_core::field::CM31::from_m31(v)) }
    #[test]
    fn partial_range_rejects_wrapped_negative_and_nonboolean_bits() {
        let mut columns: [Vec<M31>;16] = core::array::from_fn(|_| vec![M31::ZERO;16]);
        for partial in [0, 1, (1<<30)-1, 1<<30, P-1] {
            columns[2][6] = M31(partial);
            write_partial_bits(&mut columns, 0);
            let openings = StateOnlyPoseidonOpenings {
                z:core::array::from_fn(|c| lift(columns[c][6])),
                succ_z:core::array::from_fn(|c| lift(columns[c][7])),
                xor12_z:core::array::from_fn(|c| lift(columns[c][10])),
            };
            assert_eq!(partial_range(&openings).iter().all(|x| *x == QM31::ZERO), partial < 1<<30);
            if partial < 1<<30 {
                for bit in 0..30 {
                    let mut changed = openings.clone();
                    if bit < 10 { changed.z[3+bit] = lift(M31(2)); }
                    else if bit < 24 { changed.succ_z[2+bit-10] = lift(M31(2)); }
                    else { changed.xor12_z[10+bit-24] = lift(M31(2)); }
                    assert!(partial_range(&changed).iter().any(|x| *x != QM31::ZERO));
                }
            }
        }
    }
}

pub(super) fn partial_bit_cell(base: usize, bit: usize) -> (usize, usize) {
    if bit < 10 { (base + 6, 3 + bit) }
    else if bit < 24 { (base + 7, 2 + bit - 10) }
    else { (base + 10, 10 + bit - 24) }
}

pub(super) fn is_partial_bit_cell(base: usize, row: usize, column: usize) -> bool {
    (0..30).any(|bit| {
        let (cell_row, cell_column) = partial_bit_cell(base, bit);
        cell_row == row && cell_column == column
    })
}

pub(super) fn partial_range_native(columns: &[Vec<M31>;16], base: usize) -> [M31;31] {
    let mut residuals = [M31::ZERO;31];
    let mut reconstructed = M31::ZERO;
    for bit in 0..30 {
        let (row, column) = partial_bit_cell(base, bit);
        let value = columns[column][row];
        residuals[bit] = value.mul(value.sub(M31::ONE));
        reconstructed = reconstructed.add(value.mul(M31(1u32 << (bit as u32))));
    }
    residuals[30] = columns[2][base+6].sub(reconstructed);
    residuals
}
// Note: partial bit 0 at row 1014 column 3 is also used as an inverse by the research adapter positive_transfer.rs, which must never be enabled with this circuit.

#[cfg(test)]
mod shared_prep_cell_tests {
    use super::*;

    /// The pre-rewrite body of `is_partial_bit_cell` (tuple equality inside `Iterator::any`).
    fn is_partial_bit_cell_reference(base: usize, row: usize, column: usize) -> bool {
        (0..30).any(|bit| partial_bit_cell(base, bit) == (row, column))
    }

    /// A-9 and A-8: every (row, column) in a window around the cells, for several bases, agrees with the old body.
    #[test]
    fn is_partial_bit_cell_matches_reference() {
        for base in [0usize, 1, 1008, 1014, 5000] {
            for row in 0..base.saturating_add(16).min(5016) {
                for column in 0..40 {
                    assert_eq!(
                        is_partial_bit_cell(base, row, column),
                        is_partial_bit_cell_reference(base, row, column),
                        "{base} {row} {column}"
                    );
                }
            }
        }
        // Exactly the 30 distinct cells are true.
        let base = 1008;
        let mut hits = 0;
        for row in 0..2048 { for column in 0..64 { if is_partial_bit_cell(base, row, column) { hits += 1; } } }
        assert_eq!(hits, 30);
    }
}
