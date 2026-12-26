//! Allocation-bounded selected terminal for the eight-lane Pool V1 pair
//! forest. The relation keeps the frozen Tag-73 three-opening geometry and
//! packs Poseidon, 94 semantic source lanes and the 136-link Copy argument
//! into the same 29 theta lanes as the one-tree payment terminal.

use aspis_core::{
    field::{qm31_pack_base4, PreparedQm31Multiplier, CM31, M31, QM31},
    state_only_hiding::{state_only_selected_mask_value, STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS},
};

use crate::{
    poseidon2::{Digest, DIGEST_ELEMS, MERKLE_NODE_COMPRESSION_V3_TWEAK, POSEIDON2_WIDTH, RATE},
    spend::{DOMAIN_NOTE, DOMAIN_NULLIFIER, DOMAIN_OWNER_KEY},
    state_only_poseidon::{
        evaluate_state_only_poseidon_oracle_projected, StateOnlyPoseidonOpenings,
        StateOnlyPoseidonSelectors,
    },
};

use super::{
    pair_forest_copy_terminal::{
        evaluate_with_selectors, PoolV1PairForestCompiledVariantV1, Selectors,
    },
    pair_tree_profile::{PoolV1PairLatePublicStatementV1, POOL_V1_PAIR_CAPACITY},
    payment_relation::{PoolV1PrivateTransferPublicV1, PoolV1WithdrawalPublicV1},
};

pub const POOL_V1_PAIR_FOREST_TERMINAL_ROWS_V1: usize = 1024;
pub const POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1: usize = 16;
pub const POOL_V1_PAIR_FOREST_TERMINAL_POINTS_V1: usize = 3;
pub const POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1: usize =
    POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1 + STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS + 2;
pub const POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1: usize =
    POOL_V1_PAIR_FOREST_TERMINAL_POINTS_V1 * POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1;
pub const POOL_V1_PAIR_FOREST_SOURCE_SEMANTIC_LANES_V1: usize = 94;
pub const POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1: usize = 24;
pub const POOL_V1_PAIR_FOREST_POSEIDON_LANES_V1: usize = 4;
pub const POOL_V1_PAIR_FOREST_COPY_LANES_V1: usize = 1;
pub const POOL_V1_PAIR_FOREST_THETA_LANES_V1: usize = POOL_V1_PAIR_FOREST_POSEIDON_LANES_V1
    + POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1
    + POOL_V1_PAIR_FOREST_COPY_LANES_V1;
pub const POOL_V1_PAIR_FOREST_THETA_COLLISION_DEGREE_V1: usize =
    POOL_V1_PAIR_FOREST_THETA_LANES_V1 - 1;
pub const POOL_V1_PAIR_FOREST_SEMANTIC_ORACLE_INDIVIDUAL_DEGREE_V1: usize = 26;
pub const POOL_V1_PAIR_FOREST_SEMANTIC_ZEROCHECK_INDIVIDUAL_DEGREE_V1: usize = 27;
pub const POOL_V1_PAIR_FOREST_MASKED_TERMINAL_DEGREE_V1: usize = 27;
pub const POOL_V1_PAIR_FOREST_TERMINAL_FIXED_HEAP_ALLOCATIONS_V1: usize =
    if cfg!(feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit") {
        2
    } else {
        1
    };
pub const POOL_V1_PAIR_FOREST_TERMINAL_SELECTOR_HEAP_BYTES_V1: usize =
    core::mem::size_of::<Selectors>();

const SELECTED_H1_COLUMN: usize =
    POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1 + STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS;
const SELECTED_G_COLUMN: usize = SELECTED_H1_COLUMN + 1;
const VALUE_AUXILIARY_BLOCK: usize = 63;
const INPUT_OCCUPANCY_ROW: usize = 63 * 16 + 9;
const OUTPUT_OCCUPANCY_ROW: usize = 63 * 16 + 10;

const _: () = assert!(DIGEST_ELEMS == 8);
const _: () = assert!(POSEIDON2_WIDTH == 16);
const _: () = assert!(POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1 == 28);
const _: () = assert!(POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1 == 84);
const _: () = assert!(POOL_V1_PAIR_FOREST_THETA_LANES_V1 == 29);
const _: () = assert!(POOL_V1_PAIR_FOREST_THETA_COLLISION_DEGREE_V1 == 28);

mod constants {
    include!("pair_forest_semantic_terminal_constants.rs");
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolV1PairForestSemanticTerminalErrorV1 {
    InvalidPublicAmount,
    InvalidAppendTransition,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CompiledVariant {
    PrivateTransfer,
    Withdrawal,
}

#[derive(Clone, Copy)]
struct SemanticPublic<'a> {
    variant: CompiledVariant,
    pool: [u8; 32],
    deployment_domain: [u8; 32],
    anchor: Digest,
    nullifier: Digest,
    asset_id: M31,
    recipient: Option<Digest>,
    change: Digest,
    withdrawal_amount: Option<u32>,
    fee_amount: u32,
    fee_payout_token_account: [u8; 32],
    delivery_digest: [u8; 32],
    anchor_sequence: u64,
    // Read only by the R0 public-input serializer.
    #[cfg_attr(not(feature = "r0"), allow(dead_code))]
    destination: Option<[u8; 32]>,
    transition: &'a PoolV1PairLatePublicStatementV1,
}

#[inline(always)]
fn lift_m31(value: M31) -> QM31 {
    QM31::from_cm31(CM31::from_m31(value))
}

/// Count only the trailing one bits used by the twenty-level append tree.
/// The bounded form is equivalent to capping u64::trailing_ones at twenty.
fn bounded_append_carry(mut index: u64) -> usize {
    let mut carry = 0usize;
    while carry < 20 {
        if index & 1 == 0 {
            return carry;
        }
        index >>= 1u32;
        carry += 1;
    }
    carry
}

#[inline(always)]
fn add_preweighted<const N: usize>(
    packed: &mut [QM31; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1],
    start: usize,
    values: &[QM31; N],
) {
    let first = start / 4;
    let last = (start + N - 1) / 4;
    for group in first..=last {
        let lanes: [QM31; 4] = core::array::from_fn(|slot| {
            let source = 4 * group + slot;
            if source >= start && source < start + N {
                values[source - start]
            } else {
                QM31::ZERO
            }
        });
        packed[group] = packed[group].add(qm31_pack_base4(&lanes));
    }
}

/// Exact linear factoring for a contiguous source-lane interval with one
/// common selector:
///
/// `pack(s*r0, ..., s*r3) = s*pack(r0, ..., r3)`.
///
/// The global source offset may be unaligned, so the first and last groups
/// retain the same zero padding as `add_preweighted`.
#[inline(always)]
#[cfg(any(test, feature = "pool-v1-pair-forest-packed-range-audit"))]
fn add_preweighted_shared_selector<const N: usize>(
    packed: &mut [QM31; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1],
    start: usize,
    values: &[QM31; N],
    selector: QM31,
) {
    let first = start / 4;
    let last = (start + N - 1) / 4;
    for group in first..=last {
        let lanes: [QM31; 4] = core::array::from_fn(|slot| {
            let source = 4 * group + slot;
            if source >= start && source < start + N {
                values[source - start]
            } else {
                QM31::ZERO
            }
        });
        packed[group] = packed[group].add(selector.mul(qm31_pack_base4(&lanes)));
    }
}

#[inline(always)]
fn sum_high(selectors: &Selectors, ranges: &[core::ops::Range<usize>]) -> QM31 {
    let mut sum = QM31::ZERO;
    for range in ranges {
        for block in range.start..range.end {
            sum = sum.add(selectors.high[block]);
        }
    }
    sum
}

#[inline(always)]
fn reconstruct_10(view: &[QM31; 16]) -> QM31 {
    let mut acc = view[9]; let mut i = 9;
    while i > 0 { i -= 1;
        acc = acc.add(acc).add(view[i]); }
    acc
}

#[inline(always)]
fn empty_root(level: usize) -> Digest {
    let root = constants::POOL_V1_PAIR_EMPTY_ROOTS_V1[level];
    core::array::from_fn(|i| M31(root[i]))
}

fn validate_transition(
    public: SemanticPublic<'_>,
) -> Result<(), PoolV1PairForestSemanticTerminalErrorV1> {
    let source = public.transition.live_snapshot;
    let after = public.transition.candidate_afterstate;
    if source.pool != public.pool
        || source.deployment_domain != public.deployment_domain
        || source.sequence != source.next_pair_index
        || source.next_pair_index >= POOL_V1_PAIR_CAPACITY
        || match source.next_pair_index.checked_add(1) {
            Some(next) => next != after.next_pair_index,
            None => true,
        }
    {
        return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidAppendTransition);
    }
    let index = source.next_pair_index;
    let carry = bounded_append_carry(index);
    for level in 0..20 {
        if level == carry && carry < 20 {
            continue;
        }
        let expected = if level < carry || ((index >> (level as u32)) & 1) == 0 {
            empty_root(level)
        } else {
            source.frontier[level]
        };
        if after.next_frontier[level] != expected {
            return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidAppendTransition);
        }
    }
    Ok(())
}

fn poseidon_selectors(selectors: &Selectors) -> StateOnlyPoseidonSelectors {
    StateOnlyPoseidonSelectors {
        block: sum_high(selectors, &[0..57]),
        local: selectors.low,
    }
}

#[inline(never)]
fn initial_variant_selectors(
    variant: CompiledVariant,
    high27: QM31,
    high28: QM31,
    high29: QM31,
) -> (QM31, QM31, QM31, QM31) {
    match variant {
        CompiledVariant::PrivateTransfer => (
            high27,
            QM31::ZERO,
            high27.add(high28),
            high29,
        ),
        CompiledVariant::Withdrawal => (
            QM31::ZERO,
            high27.add(high28).add(high29),
            QM31::ZERO,
            QM31::ZERO,
        ),
    }
}

fn semantic_initial_and_absorption(
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> ([QM31; 16], [QM31; 16]) {
    let nodes = sum_high(selectors, &[4..25, 33..57]);
    let first_common = selectors.high[0]
        .add(selectors.high[1])
        .add(selectors.high[25])
        .add(selectors.high[30]);
    let (transfer_first, fixed, private_chunk_eight, private_chunk_two) =
        initial_variant_selectors(
            public.variant,
            selectors.high[27],
            selectors.high[28],
            selectors.high[29],
        );
    let full_initial_selector = selectors.low[0].mul(first_common.add(transfer_first).add(fixed));
    let rate_initial_selector = selectors.low[0].mul(nodes);
    let full = PreparedQm31Multiplier::new(full_initial_selector);
    let full_or_rate =
        PreparedQm31Multiplier::new(full_initial_selector.add(rate_initial_selector));
    let mut initial = core::array::from_fn(|lane| {
        if lane < RATE {
            full_or_rate.mul(openings.z[lane])
        } else {
            full.mul(openings.z[lane])
        }
    });
    let note_first = selectors.high[1]
        .add(selectors.high[30])
        .add(transfer_first);
    let domain = selectors.high[0]
        .mul_m31(DOMAIN_OWNER_KEY)
        .add(note_first.mul_m31(DOMAIN_NOTE))
        .add(selectors.high[25].mul_m31(DOMAIN_NULLIFIER));
    let length = selectors.high[0]
        .mul_m31(M31(8))
        .add(note_first.mul_m31(M31(18)))
        .add(selectors.high[25].mul_m31(M31(16)));
    initial[RATE] = initial[RATE].sub(selectors.low[0].mul(domain));
    initial[RATE + 1] = initial[RATE + 1].sub(selectors.low[0].mul(length));

    let mut chunk_eight = selectors.high[0]
        .add(selectors.high[1])
        .add(selectors.high[2])
        .add(selectors.high[25])
        .add(selectors.high[26])
        .add(selectors.high[30])
        .add(selectors.high[31]);
    let mut chunk_two = selectors.high[3].add(selectors.high[32]);
    chunk_eight = chunk_eight.add(private_chunk_eight);
    chunk_two = chunk_two.add(private_chunk_two);
    #[cfg(not(feature = "pool-v1-pair-forest-semantic-factor-audit"))]
    let absorption = absorption_lanes_literal(
        selectors.low[12],
        fixed,
        chunk_two,
        chunk_eight,
        nodes,
        &openings.z,
    );
    #[cfg(feature = "pool-v1-pair-forest-semantic-factor-audit")]
    let absorption = absorption_lanes_factored(
        selectors.low[12],
        fixed,
        chunk_two,
        chunk_eight,
        nodes,
        &openings.z,
    );
    (initial, absorption)
}

#[cfg(any(test, not(feature = "pool-v1-pair-forest-semantic-factor-audit")))]
fn absorption_lanes_literal(
    low: QM31,
    fixed: QM31,
    chunk_two: QM31,
    chunk_eight: QM31,
    nodes: QM31,
    openings: &[QM31; 16],
) -> [QM31; 16] {
    core::array::from_fn(|lane| {
        let blocks = if lane < 2 {
            fixed
        } else if lane < RATE {
            fixed.add(chunk_two)
        } else {
            fixed.add(chunk_two).add(chunk_eight).add(nodes)
        };
        low.mul(blocks).mul(openings[lane])
    })
}

#[cfg(any(test, feature = "pool-v1-pair-forest-semantic-factor-audit"))]
fn absorption_lanes_factored(
    low: QM31,
    fixed: QM31,
    chunk_two: QM31,
    chunk_eight: QM31,
    nodes: QM31,
    openings: &[QM31; 16],
) -> [QM31; 16] {
    let scales = [
        PreparedQm31Multiplier::new(low.mul(fixed)),
        PreparedQm31Multiplier::new(low.mul(fixed.add(chunk_two))),
        PreparedQm31Multiplier::new(low.mul(fixed.add(chunk_two).add(chunk_eight).add(nodes))),
    ];
    core::array::from_fn(|lane| {
        let scale = if lane < 2 {
            scales[0]
        } else if lane < RATE {
            scales[1]
        } else {
            scales[2]
        };
        scale.mul(openings[lane])
    })
}

#[inline(always)]
#[cfg(any(test, not(feature = "pool-v1-pair-forest-packed-digest-audit")))]
fn add_digest_binding(
    output: &mut [QM31; DIGEST_ELEMS],
    selector: QM31,
    opened: &[QM31; POSEIDON2_WIDTH],
    start: usize,
    expected: &Digest,
    right_tweak: bool,
) {
    for lane in 0..DIGEST_ELEMS {
        let mut target = expected[lane];
        if right_tweak && lane + 1 == DIGEST_ELEMS {
            target = target.add(MERKLE_NODE_COMPRESSION_V3_TWEAK);
        }
        output[lane] = output[lane].add(selector.mul(opened[start + lane].sub(lift_m31(target))));
    }
}

#[inline(never)]
fn add_schedule_lanes(
    packed: &mut [QM31; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1],
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) {
    let (initial, absorption) = semantic_initial_and_absorption(public, openings, selectors);
    add_preweighted(packed, 0, &initial);
    add_preweighted(packed, 16, &absorption);
}

#[inline(never)]
fn add_path_lanes(
    packed: &mut [QM31; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1],
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) {
    let path_selector = sum_high(selectors, &[57..63]).mul(
        selectors.low[1]
            .add(selectors.low[5])
            .add(selectors.low[9])
            .add(selectors.low[13]),
    );
    #[cfg(not(feature = "pool-v1-pair-forest-semantic-factor-audit"))]
    let path = path_lanes_literal(path_selector, openings);
    #[cfg(feature = "pool-v1-pair-forest-semantic-factor-audit")]
    let path = path_lanes_factored(path_selector, openings);
    add_preweighted(packed, 32, &path);
}

#[cfg(any(test, not(feature = "pool-v1-pair-forest-semantic-factor-audit")))]
fn path_lanes_literal(path_selector: QM31, openings: &StateOnlyPoseidonOpenings) -> [QM31; 17] {
    let bit = openings.z[0];
    let mut path = [QM31::ZERO; 17];
    path[0] = path_selector.mul(bit.mul(bit.sub(QM31::ONE)));
    for lane in 0..DIGEST_ELEMS {
        let current = openings.z[1 + lane];
        path[1 + lane] = path_selector
            .mul(QM31::ONE.sub(bit))
            .mul(openings.succ_z[lane].sub(current));
        path[1 + DIGEST_ELEMS + lane] = path_selector
            .mul(bit)
            .mul(openings.succ_z[RATE + lane].sub(current));
    }
    path
}

#[cfg(any(test, feature = "pool-v1-pair-forest-semantic-factor-audit"))]
fn path_lanes_factored(path_selector: QM31, openings: &StateOnlyPoseidonOpenings) -> [QM31; 17] {
    let bit = openings.z[0];
    let selected_bit = path_selector.mul(bit);
    let selected_empty = path_selector.sub(selected_bit);
    let left = PreparedQm31Multiplier::new(selected_empty);
    let right = PreparedQm31Multiplier::new(selected_bit);
    let mut path = [QM31::ZERO; 17];
    path[0] = selected_bit.mul(bit.sub(QM31::ONE));
    let current0 = openings.z[1];
    path[1] = left.mul(openings.succ_z[0].sub(current0));
    path[9] = right.mul(openings.succ_z[RATE].sub(current0));
    let current1 = openings.z[2];
    path[2] = left.mul(openings.succ_z[1].sub(current1));
    path[10] = right.mul(openings.succ_z[RATE + 1].sub(current1));
    let current2 = openings.z[3];
    path[3] = left.mul(openings.succ_z[2].sub(current2));
    path[11] = right.mul(openings.succ_z[RATE + 2].sub(current2));
    let current3 = openings.z[4];
    path[4] = left.mul(openings.succ_z[3].sub(current3));
    path[12] = right.mul(openings.succ_z[RATE + 3].sub(current3));
    let current4 = openings.z[5];
    path[5] = left.mul(openings.succ_z[4].sub(current4));
    path[13] = right.mul(openings.succ_z[RATE + 4].sub(current4));
    let current5 = openings.z[6];
    path[6] = left.mul(openings.succ_z[5].sub(current5));
    path[14] = right.mul(openings.succ_z[RATE + 5].sub(current5));
    let current6 = openings.z[7];
    path[7] = left.mul(openings.succ_z[6].sub(current6));
    path[15] = right.mul(openings.succ_z[RATE + 6].sub(current6));
    let current7 = openings.z[8];
    path[8] = left.mul(openings.succ_z[7].sub(current7));
    path[16] = right.mul(openings.succ_z[RATE + 7].sub(current7));
    path
}

#[inline(never)]
fn add_value_lanes(
    fee_amount: u32,
    packed: &mut [QM31; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1],
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) {
    let value_selectors = [
        selectors.row(16 * VALUE_AUXILIARY_BLOCK),
        selectors.row(16 * VALUE_AUXILIARY_BLOCK + 2),
        selectors.row(16 * VALUE_AUXILIARY_BLOCK + 4),
    ];
    let range_selector = QM31::ZERO
        .add(value_selectors[0])
        .add(value_selectors[1])
        .add(value_selectors[2]);
    let mut range = [QM31::ZERO; 33];
    let mut index = 0usize;
    while index < 10 {
        range[index] = openings.z[index].square().sub(openings.z[index]);
        index += 1;
    }
    index = 0;
    while index < 10 {
        range[10 + index] = openings.succ_z[index]
            .square()
            .sub(openings.succ_z[index]);
        index += 1;
    }
    index = 0;
    while index < 10 {
        range[20 + index] = openings.xor12_z[index]
            .square()
            .sub(openings.xor12_z[index]);
        index += 1;
    }
    let reconstructed = reconstruct_10(&openings.z)
        .add(reconstruct_10(&openings.succ_z).mul_m31(M31(1 << 10u32)))
        .add(reconstruct_10(&openings.xor12_z).mul_m31(M31(1 << 20u32)));
    range[30] = openings.z[10].sub(reconstructed);
    range[31] = openings.succ_z[10];
    range[32] = openings.xor12_z[10];
    #[cfg(not(feature = "pool-v1-pair-forest-packed-range-audit"))]
    {
        for residual in &mut range {
            *residual = range_selector.mul(*residual);
        }
        add_preweighted(packed, 49, &range);
    }
    #[cfg(feature = "pool-v1-pair-forest-packed-range-audit")]
    add_preweighted_shared_selector(packed, 49, &range, range_selector);

    let conservation_selector = selectors.row(16 * VALUE_AUXILIARY_BLOCK + 6);
    // Disjoint row selectors let the extra range reuse the existing packed lanes.
    let partial = super::fee_conservation::partial_range(openings);
    #[cfg(not(feature = "pool-v1-pair-forest-packed-range-audit"))]
    {
        let partial: [QM31; 31] = core::array::from_fn(|i| conservation_selector.mul(partial[i]));
        add_preweighted(packed, 49, &partial);
    }
    #[cfg(feature = "pool-v1-pair-forest-packed-range-audit")]
    add_preweighted_shared_selector(packed, 49, &partial, conservation_selector);
    let conservation = [
        conservation_selector.mul(openings.z[0].sub(openings.z[1]).sub(openings.z[2])),
        conservation_selector.mul(openings.succ_z[0].sub(openings.succ_z[1]).sub(lift_m31(M31(fee_amount)))),
    ];
    add_preweighted(packed, 82, &conservation);
}

#[inline(never)]
fn variant_expected_output(variant: CompiledVariant) -> M31 {
    match variant {
        CompiledVariant::PrivateTransfer => M31(1),
        CompiledVariant::Withdrawal => M31(0),
    }
}

#[inline(never)]
fn add_occupancy_lanes(
    packed: &mut [QM31; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1],
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) {
    let input_occupancy = selectors.row(INPUT_OCCUPANCY_ROW);
    let output_occupancy = selectors.row(OUTPUT_OCCUPANCY_ROW);
    let expected_output = variant_expected_output(public.variant);
    #[cfg(not(feature = "pool-v1-pair-forest-semantic-factor-audit"))]
    let occupancy = occupancy_lanes_literal(
        input_occupancy,
        output_occupancy,
        expected_output,
        &openings.z,
    );
    #[cfg(feature = "pool-v1-pair-forest-semantic-factor-audit")]
    let occupancy = occupancy_lanes_factored(
        input_occupancy,
        output_occupancy,
        expected_output,
        &openings.z,
    );
    add_preweighted(packed, 0, &occupancy);
}

#[cfg(any(test, not(feature = "pool-v1-pair-forest-semantic-factor-audit")))]
fn occupancy_lanes_literal(
    input_occupancy: QM31,
    output_occupancy: QM31,
    expected_output: M31,
    opened: &[QM31; 16],
) -> [QM31; 12] {
    let occupied = opened[0];
    let inverse = opened[1];
    let one_minus = QM31::ONE.sub(occupied);
    let mut occupancy = [QM31::ZERO; 12];
    let both = input_occupancy.add(output_occupancy);
    occupancy[0] = both.mul(occupied.mul(occupied.sub(QM31::ONE)));
    occupancy[1] = both.mul(opened[9].mul(inverse).sub(occupied));
    occupancy[2] = both.mul(one_minus.mul(inverse));
    for lane in 0..DIGEST_ELEMS {
        occupancy[3 + lane] = both.mul(one_minus.mul(opened[2 + lane]));
    }
    occupancy[11] = input_occupancy
        .mul(opened[10].mul(one_minus))
        .add(output_occupancy.mul(occupied.sub(lift_m31(expected_output))));
    occupancy
}

#[cfg(any(test, feature = "pool-v1-pair-forest-semantic-factor-audit"))]
fn occupancy_lanes_factored(
    input_occupancy: QM31,
    output_occupancy: QM31,
    expected_output: M31,
    opened: &[QM31; 16],
) -> [QM31; 12] {
    let occupied = opened[0];
    let inverse = opened[1];
    let one_minus = QM31::ONE.sub(occupied);
    let both = input_occupancy.add(output_occupancy);
    let occupied_selector = both.mul(occupied);
    let empty_selector = both.sub(occupied_selector);
    let empty = PreparedQm31Multiplier::new(empty_selector);
    let mut occupancy = [QM31::ZERO; 12];
    occupancy[0] = occupied_selector.mul(occupied.sub(QM31::ONE));
    occupancy[1] = both.mul(opened[9].mul(inverse).sub(occupied));
    occupancy[2] = empty.mul(inverse);
    for lane in 0..DIGEST_ELEMS {
        occupancy[3 + lane] = empty.mul(opened[2 + lane]);
    }
    occupancy[11] = input_occupancy
        .mul(opened[10].mul(one_minus))
        .add(output_occupancy.mul(occupied.sub(lift_m31(expected_output))));
    occupancy
}

#[inline(never)]
#[cfg(any(test, not(feature = "pool-v1-pair-forest-packed-digest-audit")))]
fn public_digest_lanes(
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; DIGEST_ELEMS] {
    let mut digests = [QM31::ZERO; DIGEST_ELEMS];
    add_digest_binding(
        &mut digests,
        selectors.row(56 * 16 + 11),
        &openings.z,
        0,
        &public.anchor,
        false,
    );
    add_digest_binding(
        &mut digests,
        selectors.row(26 * 16 + 11),
        &openings.z,
        0,
        &public.nullifier,
        false,
    );
    if let Some(recipient) = public.recipient {
        add_digest_binding(
            &mut digests,
            selectors.row(29 * 16 + 11),
            &openings.z,
            0,
            &recipient,
            false,
        );
    }
    add_digest_binding(
        &mut digests,
        selectors.row(32 * 16 + 11),
        &openings.z,
        0,
        &public.change,
        false,
    );

    let source = public.transition.live_snapshot;
    let after = public.transition.candidate_afterstate; let mut level_shift = 0u32; // pv-aspis-r3d: `level` as a u32
    for level in 0..20 {
        let block = 34 + level;
        if ((source.next_pair_index >> level_shift) & 1) == 0 {
            add_digest_binding(
                &mut digests,
                selectors.row(block * 16),
                &openings.z,
                RATE,
                &empty_root(level),
                true,
            );
        } else {
            add_digest_binding(
                &mut digests,
                selectors.row(block * 16 + 12),
                &openings.z,
                0,
                &source.frontier[level],
                false,
            );
        } level_shift += 1;
    }
    add_digest_binding(
        &mut digests,
        selectors.row(53 * 16 + 11),
        &openings.z,
        0,
        &after.next_root,
        false,
    );
    let carry = bounded_append_carry(source.next_pair_index);
    if carry < 20 {
        add_digest_binding(
            &mut digests,
            selectors.row((33 + carry) * 16 + 11),
            &openings.z,
            0,
            &after.next_frontier[carry],
            false,
        );
    }
    digests
}

/// Audit-only form of `public_digest_lanes` after applying the exact identity
///
/// `pack(s * d0, ..., s * d3) = s * pack(d0, ..., d3)`.
///
/// The two outputs are the unchanged semantic theta lanes 21 and 22.  Keeping
/// the literal evaluator above available to tests makes the source-level
/// equivalence executable for both variants and every selector point.
#[cfg(any(test, all(feature = "pool-v1-pair-forest-packed-digest-audit", not(feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"))))]
#[inline(always)]
fn add_digest_binding_packed(
    output: &mut [QM31; DIGEST_ELEMS / 4],
    selector: QM31,
    opened: &[QM31; POSEIDON2_WIDTH],
    start: usize,
    expected: &Digest,
    right_tweak: bool,
) {
    for group in 0..DIGEST_ELEMS / 4 {
        let residuals: [QM31; 4] = core::array::from_fn(|slot| {
            let lane = 4 * group + slot;
            let mut target = expected[lane];
            if right_tweak && lane + 1 == DIGEST_ELEMS {
                target = target.add(MERKLE_NODE_COMPRESSION_V3_TWEAK);
            }
            opened[start + lane].sub(lift_m31(target))
        });
        output[group] = output[group].add(selector.mul(qm31_pack_base4(&residuals)));
    }
}

#[cfg(any(
    test,
    all(
        feature = "pool-v1-pair-forest-packed-digest-audit",
        not(feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit")
    )
))]
#[inline(never)]
fn public_digest_packed_row_major(
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; DIGEST_ELEMS / 4] {
    let mut digests = [QM31::ZERO; DIGEST_ELEMS / 4];
    add_digest_binding_packed(
        &mut digests,
        selectors.row(56 * 16 + 11),
        &openings.z,
        0,
        &public.anchor,
        false,
    );
    add_digest_binding_packed(
        &mut digests,
        selectors.row(26 * 16 + 11),
        &openings.z,
        0,
        &public.nullifier,
        false,
    );
    if let Some(recipient) = public.recipient {
        add_digest_binding_packed(
            &mut digests,
            selectors.row(29 * 16 + 11),
            &openings.z,
            0,
            &recipient,
            false,
        );
    }
    add_digest_binding_packed(
        &mut digests,
        selectors.row(32 * 16 + 11),
        &openings.z,
        0,
        &public.change,
        false,
    );

    let source = public.transition.live_snapshot;
    let after = public.transition.candidate_afterstate;
    for level in 0..20 {
        let block = 34 + level;
        if ((source.next_pair_index >> level) & 1) == 0 {
            add_digest_binding_packed(
                &mut digests,
                selectors.row(block * 16),
                &openings.z,
                RATE,
                &empty_root(level),
                true,
            );
        } else {
            add_digest_binding_packed(
                &mut digests,
                selectors.row(block * 16 + 12),
                &openings.z,
                0,
                &source.frontier[level],
                false,
            );
        }
    }
    add_digest_binding_packed(
        &mut digests,
        selectors.row(53 * 16 + 11),
        &openings.z,
        0,
        &after.next_root,
        false,
    );
    let carry = bounded_append_carry(source.next_pair_index);
    if carry < 20 {
        add_digest_binding_packed(
            &mut digests,
            selectors.row((33 + carry) * 16 + 11),
            &openings.z,
            0,
            &after.next_frontier[carry],
            false,
        );
    }
    digests
}

#[cfg(any(
    test,
    feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"
))]
#[inline(always)]
fn left_digest_packed_selector_tensor(
    high: QM31,
    opened: [QM31; POSEIDON2_WIDTH],
    expected: Digest,
) -> [QM31; DIGEST_ELEMS / 4] {
    let prepared_high = PreparedQm31Multiplier::new(high);
    let residual0 = [
        opened[0].sub(lift_m31(expected[0])),
        opened[1].sub(lift_m31(expected[1])),
        opened[2].sub(lift_m31(expected[2])),
        opened[3].sub(lift_m31(expected[3])),
    ];
    let residual1 = [
        opened[4].sub(lift_m31(expected[4])),
        opened[5].sub(lift_m31(expected[5])),
        opened[6].sub(lift_m31(expected[6])),
        opened[7].sub(lift_m31(expected[7])),
    ];
    [
        prepared_high.mul(qm31_pack_base4(&residual0)),
        prepared_high.mul(qm31_pack_base4(&residual1)),
    ]
}

#[cfg(any(
    test,
    feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"
))]
#[inline(never)]
fn optional_recipient_packed_selector_tensor(
    recipient: Option<Digest>,
    opened: [QM31; POSEIDON2_WIDTH],
    high: QM31,
) -> [QM31; DIGEST_ELEMS / 4] {
    match recipient {
        Some(expected) => {
            let prepared_high = PreparedQm31Multiplier::new(high);
            let mut contribution = [QM31::ZERO; DIGEST_ELEMS / 4];
            let mut group = 0usize;
            while group < DIGEST_ELEMS / 4 {
                let lane = 4 * group;
                let residuals = [
                    opened[lane].sub(lift_m31(expected[lane])),
                    opened[lane + 1].sub(lift_m31(expected[lane + 1])),
                    opened[lane + 2].sub(lift_m31(expected[lane + 2])),
                    opened[lane + 3].sub(lift_m31(expected[lane + 3])),
                ];
                contribution[group] = prepared_high.mul(qm31_pack_base4(&residuals));
                group += 1;
            }
            contribution
        }
        None => [QM31::ZERO; DIGEST_ELEMS / 4],
    }
}

#[cfg(any(
    test,
    feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"
))]
#[inline(never)]
fn append_level_packed_selector_tensor(
    next_pair_index: u64,
    level: usize,
    frontier: Digest,
    opened: [QM31; POSEIDON2_WIDTH],
    high: QM31,
) -> (
    [QM31; DIGEST_ELEMS / 4],
    [QM31; DIGEST_ELEMS / 4],
) {
    let prepared_high = PreparedQm31Multiplier::new(high);
    if ((next_pair_index >> (level as u32)) & 1) == 0 {
        let expected = empty_root(level);
        let residual0 = [
            opened[RATE].sub(lift_m31(expected[0])),
            opened[RATE + 1].sub(lift_m31(expected[1])),
            opened[RATE + 2].sub(lift_m31(expected[2])),
            opened[RATE + 3].sub(lift_m31(expected[3])),
        ];
        let residual1 = [
            opened[RATE + 4].sub(lift_m31(expected[4])),
            opened[RATE + 5].sub(lift_m31(expected[5])),
            opened[RATE + 6].sub(lift_m31(expected[6])),
            opened[RATE + 7]
                .sub(lift_m31(expected[7].add(MERKLE_NODE_COMPRESSION_V3_TWEAK))),
        ];
        (
            [
                prepared_high.mul(qm31_pack_base4(&residual0)),
                prepared_high.mul(qm31_pack_base4(&residual1)),
            ],
            [QM31::ZERO; DIGEST_ELEMS / 4],
        )
    } else {
        let residual0 = [
            opened[0].sub(lift_m31(frontier[0])),
            opened[1].sub(lift_m31(frontier[1])),
            opened[2].sub(lift_m31(frontier[2])),
            opened[3].sub(lift_m31(frontier[3])),
        ];
        let residual1 = [
            opened[4].sub(lift_m31(frontier[4])),
            opened[5].sub(lift_m31(frontier[5])),
            opened[6].sub(lift_m31(frontier[6])),
            opened[7].sub(lift_m31(frontier[7])),
        ];
        (
            [QM31::ZERO; DIGEST_ELEMS / 4],
            [
                prepared_high.mul(qm31_pack_base4(&residual0)),
                prepared_high.mul(qm31_pack_base4(&residual1)),
            ],
        )
    }
}

#[cfg(any(
    test,
    feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"
))]
#[inline(always)]
fn append_levels_packed_selector_tensor(
    next_pair_index: u64,
    frontier: [Digest; 20],
    opened: [QM31; POSEIDON2_WIDTH],
    selector_high: [QM31; 64],
) -> (
    [QM31; DIGEST_ELEMS / 4],
    [QM31; DIGEST_ELEMS / 4],
) {
    let mut local0 = [QM31::ZERO; DIGEST_ELEMS / 4];
    let mut local12 = [QM31::ZERO; DIGEST_ELEMS / 4];
    let mut level = 0usize;
    while level < 20 {
        let (level0, level12) = append_level_packed_selector_tensor(
            next_pair_index,
            level,
            frontier[level],
            opened,
            selector_high[34 + level],
        );
        local0[0] = local0[0].add(level0[0]);
        local0[1] = local0[1].add(level0[1]);
        local12[0] = local12[0].add(level12[0]);
        local12[1] = local12[1].add(level12[1]);
        level += 1;
    }
    (local0, local12)
}

#[cfg(any(
    test,
    feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"
))]
#[inline(never)]
fn optional_carry_packed_selector_tensor(
    carry: usize,
    opened: [QM31; POSEIDON2_WIDTH],
    high: QM31,
    frontier: Digest,
) -> [QM31; DIGEST_ELEMS / 4] {
    if carry < 20 {
        let prepared_high = PreparedQm31Multiplier::new(high);
        let residual0 = [
            opened[0].sub(lift_m31(frontier[0])),
            opened[1].sub(lift_m31(frontier[1])),
            opened[2].sub(lift_m31(frontier[2])),
            opened[3].sub(lift_m31(frontier[3])),
        ];
        let residual1 = [
            opened[4].sub(lift_m31(frontier[4])),
            opened[5].sub(lift_m31(frontier[5])),
            opened[6].sub(lift_m31(frontier[6])),
            opened[7].sub(lift_m31(frontier[7])),
        ];
        [
            prepared_high.mul(qm31_pack_base4(&residual0)),
            prepared_high.mul(qm31_pack_base4(&residual1)),
        ]
    } else {
        [QM31::ZERO; DIGEST_ELEMS / 4]
    }
}

/// Exact selector-tensor form of the packed public digest constraints:
///
/// `sum_e high[b_e] * low[l_e] * residual_e`
///
/// is contracted as
///
/// `sum_l low[l] * (sum_{e:l_e=l} high[b_e] * residual_e)`.
///
/// The frozen binding grammar uses only locals 0, 11 and 12. No row,
/// expected digest, tweak, semantic lane or transcript value changes.
#[cfg(any(
    test,
    feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"
))]
#[inline(never)]
fn public_digest_packed_selector_tensor(
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; DIGEST_ELEMS / 4] {
    let mut local_sums = [[QM31::ZERO; DIGEST_ELEMS / 4]; 3];
    let anchor = left_digest_packed_selector_tensor(
        selectors.high[56],
        openings.z,
        public.anchor,
    );
    local_sums[1][0] = local_sums[1][0].add(anchor[0]);
    local_sums[1][1] = local_sums[1][1].add(anchor[1]);
    let nullifier = left_digest_packed_selector_tensor(
        selectors.high[26],
        openings.z,
        public.nullifier,
    );
    local_sums[1][0] = local_sums[1][0].add(nullifier[0]);
    local_sums[1][1] = local_sums[1][1].add(nullifier[1]);
    let recipient = optional_recipient_packed_selector_tensor(
        public.recipient,
        openings.z,
        selectors.high[29],
    );
    local_sums[1][0] = local_sums[1][0].add(recipient[0]);
    local_sums[1][1] = local_sums[1][1].add(recipient[1]);
    let change = left_digest_packed_selector_tensor(
        selectors.high[32],
        openings.z,
        public.change,
    );
    local_sums[1][0] = local_sums[1][0].add(change[0]);
    local_sums[1][1] = local_sums[1][1].add(change[1]);

    let source = public.transition.live_snapshot;
    let after = public.transition.candidate_afterstate;
    let next_pair_index = source.next_pair_index;
    let source_frontier = source.frontier;
    let opened_z = openings.z;
    let selector_high = selectors.high;
    let (append_local0, append_local12) = append_levels_packed_selector_tensor(
        next_pair_index,
        source_frontier,
        opened_z,
        selector_high,
    );
    local_sums[0][0] = local_sums[0][0].add(append_local0[0]);
    local_sums[0][1] = local_sums[0][1].add(append_local0[1]);
    local_sums[2][0] = local_sums[2][0].add(append_local12[0]);
    local_sums[2][1] = local_sums[2][1].add(append_local12[1]);
    let next_root = left_digest_packed_selector_tensor(
        selector_high[53],
        opened_z,
        after.next_root,
    );
    local_sums[1][0] = local_sums[1][0].add(next_root[0]);
    local_sums[1][1] = local_sums[1][1].add(next_root[1]);
    let carry = bounded_append_carry(next_pair_index);
    let carry_index = core::cmp::min(carry, 19);
    let carry_contribution = optional_carry_packed_selector_tensor(
        carry,
        opened_z,
        selector_high[33 + carry_index],
        after.next_frontier[carry_index],
    );
    local_sums[1][0] = local_sums[1][0].add(carry_contribution[0]);
    local_sums[1][1] = local_sums[1][1].add(carry_contribution[1]);

    let mut output = [QM31::ZERO; DIGEST_ELEMS / 4];
    let low0 = PreparedQm31Multiplier::new(selectors.low[0]);
    output[0] = output[0].add(low0.mul(local_sums[0][0]));
    output[1] = output[1].add(low0.mul(local_sums[0][1]));
    let low11 = PreparedQm31Multiplier::new(selectors.low[11]);
    output[0] = output[0].add(low11.mul(local_sums[1][0]));
    output[1] = output[1].add(low11.mul(local_sums[1][1]));
    let low12 = PreparedQm31Multiplier::new(selectors.low[12]);
    output[0] = output[0].add(low12.mul(local_sums[2][0]));
    output[1] = output[1].add(low12.mul(local_sums[2][1]));
    output
}

#[cfg(any(test, feature = "pool-v1-pair-forest-packed-digest-audit"))]
#[inline(always)]
fn public_digest_packed(
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; DIGEST_ELEMS / 4] {
    #[cfg(not(feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"))]
    return public_digest_packed_row_major(public, openings, selectors);
    #[cfg(feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit")]
    return public_digest_packed_selector_tensor(public, openings, selectors);
}

#[inline(never)]
fn scalar_lanes(
    variant: CompiledVariant,
    withdrawal_amount_present: bool,
    input_asset: QM31,
    mut output_scalar: QM31,
    private_transfer_term: QM31,
    withdrawal_term: QM31,
) -> [QM31; 2] {
    match variant {
        CompiledVariant::PrivateTransfer => {
            output_scalar = output_scalar.add(private_transfer_term);
        }
        CompiledVariant::Withdrawal => {
            if withdrawal_amount_present {
                output_scalar = output_scalar.add(withdrawal_term);
            }
        }
    }
    [input_asset, output_scalar]
}

fn semantic_packed(
    public: SemanticPublic<'_>,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1] {
    let mut packed = [QM31::ZERO; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1];
    add_schedule_lanes(&mut packed, public, openings, selectors);
    add_path_lanes(&mut packed, openings, selectors);
    add_value_lanes(public.fee_amount, &mut packed, openings, selectors);
    add_occupancy_lanes(&mut packed, public, openings, selectors);
    #[cfg(not(feature = "pool-v1-pair-forest-packed-digest-audit"))]
    add_preweighted(
        &mut packed,
        84,
        &public_digest_lanes(public, openings, selectors),
    );
    #[cfg(feature = "pool-v1-pair-forest-packed-digest-audit")]
    {
        let digests = public_digest_packed(public, openings, selectors);
        packed[84 / 4] = packed[84 / 4].add(digests[0]);
        packed[84 / 4 + 1] = packed[84 / 4 + 1].add(digests[1]);
    }
    let asset_difference = openings.z[1].sub(lift_m31(public.asset_id));
    let input_asset = selectors.row(2 * 16 + 12).mul(asset_difference);
    let output_scalar = selectors.row(31 * 16 + 12).mul(asset_difference);
    let private_transfer_term = selectors.row(28 * 16 + 12).mul(asset_difference);
    let withdrawal_amount_value = public.withdrawal_amount.unwrap_or(0);
    let withdrawal_term = selectors
        .row(16 * VALUE_AUXILIARY_BLOCK + 2)
        .mul(openings.z[10].sub(lift_m31(M31(withdrawal_amount_value))));
    let scalars = scalar_lanes(
        public.variant,
        public.withdrawal_amount.is_some(),
        input_asset,
        output_scalar,
        private_transfer_term,
        withdrawal_term,
    );
    add_preweighted(&mut packed, 92, &scalars);
    packed
}

fn selected_claim(
    claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
    point: usize,
    column: usize,
) -> QM31 {
    claims[point * POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1 + column]
}

#[inline(never)]
fn copy_variant(variant: CompiledVariant) -> PoolV1PairForestCompiledVariantV1 {
    match variant {
        CompiledVariant::PrivateTransfer => PoolV1PairForestCompiledVariantV1::PrivateTransfer,
        CompiledVariant::Withdrawal => PoolV1PairForestCompiledVariantV1::Withdrawal,
    }
}

fn equality_value(left: &[QM31; 10], right: &[QM31; 10]) -> QM31 {
    let factor = |a: QM31, b: QM31| {
        let ab = a.mul(b);
        QM31::ONE.sub(a).sub(b).add(ab).add(ab)
    };
    let mut product = factor(left[0], right[0]);
    let mut index = 1usize;
    while index < left.len() {
        product = product.mul(factor(left[index], right[index]));
        index += 1;
    }
    product
}

/// The public withdrawal amount guard of `composition_parts`, unchanged, in
/// its own `bool` function so that the emitted Lean has a known result type.
#[inline(always)]
fn invalid_withdrawal_amount(withdrawal_amount: Option<u32>) -> bool {
    match withdrawal_amount {
        None => false,
        Some(amount) => amount == 0 || amount >= (1 << 30u32),
    }
}

#[allow(clippy::type_complexity)]
fn composition_parts(
    public: SemanticPublic<'_>,
    claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
    point: &[QM31; 10],
    lambda: QM31,
    chi: QM31,
    theta: QM31,
) -> Result<
    (
        QM31,
        [QM31; 16],
        [QM31; STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS],
        QM31,
        QM31,
        QM31,
    ),
    PoolV1PairForestSemanticTerminalErrorV1,
> {
    let (value,c1,m,g,h,a)=composition_pair(public,claims,point,lambda,chi,theta,theta,lambda,chi)?;
    Ok((value.c0(),c1,m,g,h,a))
}

fn composition_pair(
    public: SemanticPublic<'_>,
    claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
    point: &[QM31; 10],
    lambda: QM31,
    chi: QM31,
    theta: QM31,
    other: QM31,
    lambda2: QM31,
    chi2: QM31,
) -> Result<
    (
        aspis_core::field::WideExact,
        [QM31; 16],
        [QM31; STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS],
        QM31,
        QM31,
        QM31,
    ),
    PoolV1PairForestSemanticTerminalErrorV1,
> {
    let invalid_amount = invalid_withdrawal_amount(public.withdrawal_amount);
    if invalid_amount || public.fee_amount >= crate::VALUE_LIMIT {
        return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidPublicAmount);
    }
    if let Err(_) = super::payment_relation::validate_fee(public.fee_amount, &public.fee_payout_token_account) {
        return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidPublicAmount);
    }
    validate_transition(public)?;
    let openings = StateOnlyPoseidonOpenings {
        z: core::array::from_fn(|column| selected_claim(claims, 0, column)),
        succ_z: core::array::from_fn(|column| selected_claim(claims, 1, column)),
        xor12_z: core::array::from_fn(|column| selected_claim(claims, 2, column)),
    };
    let mask_only = core::array::from_fn(|column| {
        selected_claim(
            claims,
            0,
            POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1 + column,
        )
    });
    let selectors = Selectors::boxed_at_point(point);
    let poseidon =
        evaluate_state_only_poseidon_oracle_projected(&openings, &poseidon_selectors(&selectors));
    let semantic = semantic_packed(public, &openings, &selectors);
    let h1_z = selected_claim(claims, 0, SELECTED_H1_COLUMN);
    let g=selected_claim(claims,0,SELECTED_G_COLUMN);
    let variant=copy_variant(public.variant);
    let append=public.transition.live_snapshot.next_pair_index;
    #[cfg(feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit")]
    let ([mut composition,mut high],active)=super::pair_forest_copy_terminal::evaluate_both(
        &openings.z,[h1_z,g],&selectors,[lambda,lambda2],[chi,chi2],append,variant);
    #[cfg(not(feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit"))]
    let ([mut composition,mut high],active)={
        let lo=evaluate_with_selectors(&openings.z,h1_z,&selectors,lambda,chi,append,variant);
        let hi=evaluate_with_selectors(&openings.z,g,&selectors,lambda2,chi2,append,variant);
        ([lo.residual,hi.residual],lo.active)
    };
    let prepared_theta = PreparedQm31Multiplier::new(theta);
    let second = PreparedQm31Multiplier::new(other);
    let mut index = semantic.len(); while index > 0 { index -= 1;
        composition = prepared_theta.mul(composition).add(semantic[index]);
        high = second.mul(high).add(semantic[index]);
    }
    let mut index = poseidon.len(); while index > 0 { index -= 1;
        composition = prepared_theta.mul(composition).add(poseidon[index]);
        high = second.mul(high).add(poseidon[index]);
    }
    Ok((
        aspis_core::field::WideExact::new(composition,high),
        openings.z,
        mask_only,
        selected_claim(claims, 0, SELECTED_G_COLUMN),
        h1_z,
        active,
    ))
}

fn terminal_parts(
    public: SemanticPublic<'_>,
    claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
    point: &[QM31; 10],
    lambda: QM31,
    chi: QM31,
    theta: QM31,
    zerocheck_point: &[QM31; 10],
    mu: QM31,
) -> Result<
    (
        QM31,
        [QM31; 16],
        [QM31; STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS],
        QM31,
    ),
    PoolV1PairForestSemanticTerminalErrorV1,
> {
    let (composition, c1, mask_only, g, h1_z, copy_active) =
        composition_parts(public, claims, point, lambda, chi, theta)?;
    let original = equality_value(zerocheck_point, point)
        .mul(composition)
        .add(mu.mul(h1_z))
        .add(mu.mul(mu).mul(QM31::ONE.sub(copy_active).mul(h1_z)));
    Ok((original, c1, mask_only, g))
}

fn private_public<'a>(
    public: &PoolV1PrivateTransferPublicV1,
    transition: &'a PoolV1PairLatePublicStatementV1,
) -> SemanticPublic<'a> {
    SemanticPublic {
        variant: CompiledVariant::PrivateTransfer,
        pool: public.pool,
        deployment_domain: public.deployment_domain,
        anchor: public.anchor_root,
        nullifier: public.nullifier,
        asset_id: public.asset_id,
        recipient: Some(public.recipient_commitment),
        change: public.change_commitment,
        withdrawal_amount: None,
        fee_amount: public.fee_amount,
        fee_payout_token_account: public.fee_payout_token_account,
        delivery_digest: public.delivery_digest,
        anchor_sequence: public.anchor_sequence,
        destination: None,
        transition,
    }
}

fn withdrawal_public<'a>(
    public: &PoolV1WithdrawalPublicV1,
    transition: &'a PoolV1PairLatePublicStatementV1,
) -> SemanticPublic<'a> {
    SemanticPublic {
        variant: CompiledVariant::Withdrawal,
        pool: public.pool,
        deployment_domain: public.deployment_domain,
        anchor: public.anchor_root,
        nullifier: public.nullifier,
        asset_id: public.asset_id,
        recipient: None,
        change: public.change_commitment,
        withdrawal_amount: Some(public.amount),
        fee_amount: public.fee_amount,
        fee_payout_token_account: public.fee_payout_token_account,
        delivery_digest: public.delivery_digest,
        anchor_sequence: public.anchor_sequence,
        destination: Some(public.destination_token_account),
        transition,
    }
}

macro_rules! define_variant_terminal {
    ($composition:ident, $unmasked:ident, $masked:ident, $public_ty:ty, $convert:ident) => {
        #[allow(clippy::too_many_arguments)]
        pub fn $composition(
            public: &$public_ty,
            transition: &PoolV1PairLatePublicStatementV1,
            claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
            point: &[QM31; 10],
            lambda: QM31,
            chi: QM31,
            theta: QM31,
        ) -> Result<QM31, PoolV1PairForestSemanticTerminalErrorV1> {
            Ok(composition_parts(
                $convert(public, transition),
                claims,
                point,
                lambda,
                chi,
                theta,
            )?
            .0)
        }

        #[allow(clippy::too_many_arguments)]
        pub fn $unmasked(
            public: &$public_ty,
            transition: &PoolV1PairLatePublicStatementV1,
            claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
            point: &[QM31; 10],
            lambda: QM31,
            chi: QM31,
            theta: QM31,
            zerocheck_point: &[QM31; 10],
            mu: QM31,
        ) -> Result<QM31, PoolV1PairForestSemanticTerminalErrorV1> {
            Ok(terminal_parts(
                $convert(public, transition),
                claims,
                point,
                lambda,
                chi,
                theta,
                zerocheck_point,
                mu,
            )?
            .0)
        }

        #[allow(clippy::too_many_arguments)]
        #[inline(never)]
        pub fn $masked(
            public: &$public_ty,
            transition: &PoolV1PairLatePublicStatementV1,
            claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
            point: &[QM31; 10],
            lambda: QM31,
            chi: QM31,
            theta: QM31,
            zerocheck_point: &[QM31; 10],
            mu: QM31,
            eta: QM31,
        ) -> Result<QM31, PoolV1PairForestSemanticTerminalErrorV1> {
            let (original, c1, mask_only, g) = terminal_parts(
                $convert(public, transition),
                claims,
                point,
                lambda,
                chi,
                theta,
                zerocheck_point,
                mu,
            )?;
            Ok(state_only_selected_mask_value(&c1, &mask_only, g, point).add(eta.mul(original)))
        }
    };
}

define_variant_terminal!(
    evaluate_pool_v1_pair_forest_private_transfer_selected_constraint_composition_compiled_v1,
    evaluate_pool_v1_pair_forest_private_transfer_selected_unmasked_terminal_compiled_tag73_v1,
    evaluate_pool_v1_pair_forest_private_transfer_selected_masked_terminal_compiled_tag73_v1,
    PoolV1PrivateTransferPublicV1,
    private_public
);

define_variant_terminal!(
    evaluate_pool_v1_pair_forest_withdrawal_selected_constraint_composition_compiled_v1,
    evaluate_pool_v1_pair_forest_withdrawal_selected_unmasked_terminal_compiled_tag73_v1,
    evaluate_pool_v1_pair_forest_withdrawal_selected_masked_terminal_compiled_tag73_v1,
    PoolV1WithdrawalPublicV1,
    withdrawal_public
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        pool_v1::{
            build_pool_v1_pair_forest_copy_helper_v1,
            pair_forest_trace::{
                compile_pool_v1_pair_forest_private_transfer_merged_c1_v1,
                compile_pool_v1_pair_forest_withdrawal_merged_c1_v1,
                PoolV1PairForestInputNoteWitnessV1, PoolV1PairForestMergedC1CompilationV1,
                PoolV1PairForestPrivateTransferWitnessV1, PoolV1PairForestWithdrawalWitnessV1,
            },
            pair_trace::PoolV1PairInputNoteWitnessV1,
            pool_v1_note_commitment, pool_v1_nullifier, pool_v1_tree_parent,
            IncrementalMerkleTreeV1, PoolV1MembershipWitnessV1, PoolV1OutputNoteWitnessV1,
            PoolV1PairLeafWitnessV1, PoolV1PaymentRelationContextV1, PoolV1PaymentRuntimeBindingV1,
            POOL_V1_PAIR_TREE_DEPTH,
        },
        spend::derive_owner_key,
    };

    #[test]
    fn generated_pair_empty_roots_replay_exactly() {
        let zero = [M31::ZERO; DIGEST_ELEMS];
        let mut expected = [zero; 21];
        expected[0] = pool_v1_tree_parent(&zero, &zero);
        for level in 0..20 {
            expected[level + 1] = pool_v1_tree_parent(&expected[level], &expected[level]);
        }
        assert_eq!(expected, core::array::from_fn(empty_root));
    }

    fn digest(seed: u32) -> Digest {
        core::array::from_fn(|lane| M31(seed + 17 * lane as u32 + 1))
    }

    fn pair_empty_roots() -> [Digest; POOL_V1_PAIR_TREE_DEPTH + 1] {
        core::array::from_fn(empty_root)
    }

    fn snapshot_at(
        pool: [u8; 32],
        deployment_domain: [u8; 32],
        index: u64,
    ) -> super::super::PoolV1PairLiveSnapshotV1 {
        let empty = pair_empty_roots();
        let mut tree = IncrementalMerkleTreeV1::from_parts_with_empty_roots(
            0,
            empty[POOL_V1_PAIR_TREE_DEPTH],
            core::array::from_fn(|level| empty[level]),
            &empty,
        )
        .unwrap();
        for leaf in 0..index {
            tree = tree
                .append_one_with_empty_roots(digest(20_000 + 32 * leaf as u32), &empty)
                .unwrap()
                .0;
        }
        super::super::PoolV1PairLiveSnapshotV1 {
            pool,
            deployment_domain,
            sequence: index,
            next_pair_index: index,
            current_root: tree.root,
            frontier: tree.frontier,
        }
    }

    fn input_witness(value: u32) -> PoolV1PairForestInputNoteWitnessV1 {
        let nullifier_key = digest(10);
        let salt = digest(100);
        let asset = M31(77);
        let owner = derive_owner_key(&nullifier_key);
        let input_commitment = pool_v1_note_commitment(&owner, value, asset, &salt);
        PoolV1PairForestInputNoteWitnessV1 {
            pair: PoolV1PairInputNoteWitnessV1 {
                nullifier_key,
                salt,
                value,
                pair_leaf: PoolV1PairLeafWitnessV1::two_outputs(input_commitment, digest(900))
                    .unwrap(),
                selected_second: false,
                membership: PoolV1MembershipWitnessV1 {
                    siblings: core::array::from_fn(|level| digest(2_000 + 20 * level as u32)),
                    index: 0x5_4321,
                },
            },
            super_root_siblings: [digest(3_000), digest(3_100), digest(3_200)],
            super_root_directions: [true, false, true],
        }
    }

    fn global_anchor(input: &PoolV1PairForestInputNoteWitnessV1) -> Digest {
        let mut current = input.pair.pair_leaf.leaf_digest().unwrap();
        for level in 0..POOL_V1_PAIR_TREE_DEPTH {
            let sibling = input.pair.membership.siblings[level];
            current = if ((input.pair.membership.index >> level) & 1) == 0 {
                pool_v1_tree_parent(&current, &sibling)
            } else {
                pool_v1_tree_parent(&sibling, &current)
            };
        }
        for level in 0..3 {
            let sibling = input.super_root_siblings[level];
            current = if input.super_root_directions[level] {
                pool_v1_tree_parent(&sibling, &current)
            } else {
                pool_v1_tree_parent(&current, &sibling)
            };
        }
        current
    }

    fn output(seed: u32, value: u32) -> PoolV1OutputNoteWitnessV1 {
        PoolV1OutputNoteWitnessV1 {
            owner_key: digest(seed),
            salt: digest(seed + 100),
            value,
        }
    }

    fn context<'a>(
        pool: [u8; 32],
        deployment_domain: [u8; 32],
        anchor: Digest,
        asset_id: M31,
    ) -> PoolV1PaymentRelationContextV1<'a> {
        PoolV1PaymentRelationContextV1 {
            runtime_binding: PoolV1PaymentRuntimeBindingV1 {
                pool,
                deployment_domain,
                anchor_sequence: 42,
                anchor_root: anchor,
                asset_id,
            },
            spent_nullifiers: &[],
        }
    }

    fn transfer_at(
        index: u64,
    ) -> (
        PoolV1PrivateTransferPublicV1,
        PoolV1PairForestMergedC1CompilationV1,
    ) {
        let input = input_witness(1_000);
        let witness = PoolV1PairForestPrivateTransferWitnessV1 {
            input,
            recipient: output(300, 600),
            change: output(500, 400),
        };
        let asset_id = M31(77);
        let anchor = global_anchor(&witness.input);
        let public = PoolV1PrivateTransferPublicV1 {
            fee_amount: 0,
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            pool: [1; 32],
            deployment_domain: [2; 32],
            anchor_sequence: 42,
            anchor_root: anchor,
            nullifier: pool_v1_nullifier(
                &witness.input.pair.nullifier_key,
                &witness.input.pair.salt,
            ),
            asset_id,
            recipient_commitment: pool_v1_note_commitment(
                &witness.recipient.owner_key,
                witness.recipient.value,
                asset_id,
                &witness.recipient.salt,
            ),
            change_commitment: pool_v1_note_commitment(
                &witness.change.owner_key,
                witness.change.value,
                asset_id,
                &witness.change.salt,
            ),
        };
        let compiled = compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(
            &public,
            &witness,
            context(public.pool, public.deployment_domain, anchor, asset_id),
            snapshot_at(public.pool, public.deployment_domain, index),
        )
        .unwrap();
        (public, compiled)
    }

    fn withdrawal_at(
        index: u64,
    ) -> (
        PoolV1WithdrawalPublicV1,
        PoolV1PairForestMergedC1CompilationV1,
    ) {
        let input = input_witness(1_000);
        let witness = PoolV1PairForestWithdrawalWitnessV1 {
            input,
            change: output(700, 750),
        };
        let asset_id = M31(77);
        let anchor = global_anchor(&witness.input);
        let public = PoolV1WithdrawalPublicV1 {
            fee_amount: 0,
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            pool: [1; 32],
            deployment_domain: [2; 32],
            anchor_sequence: 42,
            anchor_root: anchor,
            nullifier: pool_v1_nullifier(
                &witness.input.pair.nullifier_key,
                &witness.input.pair.salt,
            ),
            asset_id,
            amount: 250,
            destination_token_account: [9; 32],
            change_commitment: pool_v1_note_commitment(
                &witness.change.owner_key,
                witness.change.value,
                asset_id,
                &witness.change.salt,
            ),
        };
        let compiled = compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(
            &public,
            &witness,
            context(public.pool, public.deployment_domain, anchor, asset_id),
            snapshot_at(public.pool, public.deployment_domain, index),
        )
        .unwrap();
        (public, compiled)
    }

    fn boolean_point(row: usize) -> [QM31; 10] {
        core::array::from_fn(|coordinate| lift_m31(M31(((row >> (9 - coordinate)) & 1) as u32)))
    }

    fn compiled_openings_at(
        compiled: &PoolV1PairForestMergedC1CompilationV1,
        row: usize,
    ) -> StateOnlyPoseidonOpenings {
        let rows = [row, (row + 1) & 1023, row ^ 12];
        StateOnlyPoseidonOpenings {
            z: core::array::from_fn(|column| lift_m31(compiled.semantic_c1.c1[column][rows[0]])),
            succ_z: core::array::from_fn(|column| lift_m31(compiled.semantic_c1.c1[column][rows[1]])),
            xor12_z: core::array::from_fn(|column| lift_m31(compiled.semantic_c1.c1[column][rows[2]])),
        }
    }

    fn literal_public_digest_packed(
        public: SemanticPublic<'_>,
        openings: &StateOnlyPoseidonOpenings,
        selectors: &Selectors,
    ) -> [QM31; DIGEST_ELEMS / 4] {
        let lanes = public_digest_lanes(public, openings, selectors);
        core::array::from_fn(|group| qm31_pack_base4(&lanes[4 * group..4 * group + 4]))
    }

    fn assert_public_digest_factoring_on_every_boolean_row(
        public: SemanticPublic<'_>,
        compiled: &PoolV1PairForestMergedC1CompilationV1,
        variant: &str,
    ) {
        for row in 0..POOL_V1_PAIR_FOREST_TERMINAL_ROWS_V1 {
            let selectors = Selectors::boxed_at_point(&boolean_point(row));
            let openings = compiled_openings_at(compiled, row);
            assert_eq!(
                public_digest_packed(public, &openings, &selectors),
                literal_public_digest_packed(public, &openings, &selectors),
                "{variant} public-digest factoring mismatch at Boolean row {row}"
            );
        }
    }

    fn next_test_m31(state: &mut u64) -> M31 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        M31(((*state >> 32) as u32) % 2_147_483_647)
    }

    fn next_test_qm31(state: &mut u64) -> QM31 {
        QM31 {
            c0: CM31 {
                a: next_test_m31(state),
                b: next_test_m31(state),
            },
            c1: CM31 {
                a: next_test_m31(state),
                b: next_test_m31(state),
            },
        }
    }

    #[test]
    fn semantic_common_factor_kernels_equal_literal_off_domain() {
        let mut state = 0x6661_6374_6f72_7631u64;
        for sample in 0..128 {
            let low = next_test_qm31(&mut state);
            let fixed = next_test_qm31(&mut state);
            let chunk_two = next_test_qm31(&mut state);
            let chunk_eight = next_test_qm31(&mut state);
            let nodes = next_test_qm31(&mut state);
            let openings = StateOnlyPoseidonOpenings {
                z: core::array::from_fn(|_| next_test_qm31(&mut state)),
                succ_z: core::array::from_fn(|_| next_test_qm31(&mut state)),
                xor12_z: core::array::from_fn(|_| next_test_qm31(&mut state)),
            };
            assert_eq!(
                absorption_lanes_factored(low, fixed, chunk_two, chunk_eight, nodes, &openings.z,),
                absorption_lanes_literal(low, fixed, chunk_two, chunk_eight, nodes, &openings.z,),
                "absorption mismatch at sample {sample}",
            );
            let path_selector = next_test_qm31(&mut state);
            assert_eq!(
                path_lanes_factored(path_selector, &openings),
                path_lanes_literal(path_selector, &openings),
                "path mismatch at sample {sample}",
            );
            let input_selector = next_test_qm31(&mut state);
            let output_selector = next_test_qm31(&mut state);
            let expected_output = M31((sample & 1) as u32);
            assert_eq!(
                occupancy_lanes_factored(
                    input_selector,
                    output_selector,
                    expected_output,
                    &openings.z,
                ),
                occupancy_lanes_literal(
                    input_selector,
                    output_selector,
                    expected_output,
                    &openings.z,
                ),
                "occupancy mismatch at sample {sample}",
            );
        }
    }

    #[test]
    fn packed_range_shared_selector_equals_literal_off_domain() {
        let mut state = 0x7261_6e67_655f_7631u64;
        for sample in 0..128 {
            let selector = next_test_qm31(&mut state);
            let residuals: [QM31; 33] = core::array::from_fn(|_| next_test_qm31(&mut state));
            let selected = residuals.map(|residual| selector.mul(residual));
            let mut literal = [QM31::ZERO; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1];
            let mut factored = literal;
            add_preweighted(&mut literal, 49, &selected);
            add_preweighted_shared_selector(&mut factored, 49, &residuals, selector);
            assert_eq!(
                factored, literal,
                "packed range mismatch at off-domain sample {sample}"
            );
            // The version-2 partial uses 31 lanes at the same unaligned offset.
            let short: [QM31; 31] = core::array::from_fn(|i| residuals[i]);
            let mut literal = [QM31::ZERO; POOL_V1_PAIR_FOREST_PACKED_SEMANTIC_LANES_V1];
            let mut factored = literal;
            add_preweighted(&mut literal, 49, &short.map(|r| selector.mul(r)));
            add_preweighted_shared_selector(&mut factored, 49, &short, selector);
            assert_eq!(factored, literal, "partial range sample {sample}");
        }
    }

    fn assert_public_digest_factoring_off_domain(public: SemanticPublic<'_>, variant: &str) {
        let mut state = 0x51ec_70a5_d163_357bu64;
        for sample in 0..64 {
            let point = core::array::from_fn(|_| next_test_qm31(&mut state));
            let selectors = Selectors::boxed_at_point(&point);
            let openings = StateOnlyPoseidonOpenings {
                z: core::array::from_fn(|_| next_test_qm31(&mut state)),
                succ_z: core::array::from_fn(|_| next_test_qm31(&mut state)),
                xor12_z: core::array::from_fn(|_| next_test_qm31(&mut state)),
            };
            assert_eq!(
                public_digest_packed(public, &openings, &selectors),
                literal_public_digest_packed(public, &openings, &selectors),
                "{variant} public-digest factoring mismatch at off-domain sample {sample}"
            );
        }
    }

    fn claims_at(
        compiled: &PoolV1PairForestMergedC1CompilationV1,
        helper: &[QM31],
        row: usize,
    ) -> [QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1] {
        let rows = [row, (row + 1) & 1023, row ^ 12];
        let mut claims = [QM31::ZERO; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1];
        for point in 0..3 {
            for column in 0..16 {
                claims[point * 28 + column] = lift_m31(compiled.semantic_c1.c1[column][rows[point]]);
            }
        }
        claims[SELECTED_H1_COLUMN] = helper[row];
        claims
    }

    fn assert_honest_transfer_rows(
        public: &PoolV1PrivateTransferPublicV1,
        compiled: &PoolV1PairForestMergedC1CompilationV1,
    ) {
        let lambda = lift_m31(M31(19));
        let chi = lift_m31(M31(23));
        let theta = lift_m31(M31(29));
        let helper = build_pool_v1_pair_forest_copy_helper_v1(
            &compiled.trace,
            compiled.public_statement.live_snapshot.next_pair_index,
            lambda,
            chi,
        )
        .unwrap();
        for row in 0..1024 {
            let point = boolean_point(row);
            let value = evaluate_pool_v1_pair_forest_private_transfer_selected_constraint_composition_compiled_v1(
                public,
                &compiled.public_statement,
                &claims_at(compiled, &helper, row),
                &point,
                lambda,
                chi,
                theta,
            )
            .unwrap();
            assert_eq!(value, QM31::ZERO, "nonzero transfer row {row}");
        }
    }

    fn assert_honest_withdrawal_rows(
        public: &PoolV1WithdrawalPublicV1,
        compiled: &PoolV1PairForestMergedC1CompilationV1,
    ) {
        let lambda = lift_m31(M31(31));
        let chi = lift_m31(M31(37));
        let theta = lift_m31(M31(41));
        let helper = build_pool_v1_pair_forest_copy_helper_v1(
            &compiled.trace,
            compiled.public_statement.live_snapshot.next_pair_index,
            lambda,
            chi,
        )
        .unwrap();
        for row in 0..1024 {
            let point = boolean_point(row);
            let value = evaluate_pool_v1_pair_forest_withdrawal_selected_constraint_composition_compiled_v1(
                public,
                &compiled.public_statement,
                &claims_at(compiled, &helper, row),
                &point,
                lambda,
                chi,
                theta,
            )
            .unwrap();
            assert_eq!(value, QM31::ZERO, "nonzero withdrawal row {row}");
        }
    }

    #[test]
    fn honest_transfer_and_withdrawal_vanish_on_every_boolean_row() {
        let (transfer_public, transfer) = transfer_at(13);
        assert_honest_transfer_rows(&transfer_public, &transfer);
        let (withdrawal_public, withdrawal) = withdrawal_at(13);
        assert_honest_withdrawal_rows(&withdrawal_public, &withdrawal);
    }

    #[test]
    fn packed_public_digest_matches_all_transfer_and_withdrawal_bindings() {
        let (transfer_public, transfer) = transfer_at(13);
        for index in [0, 13, 0x5_5555, 0xa_aaaa, (1 << 20) - 1] {
            let mut transition = transfer.public_statement;
            transition.live_snapshot.next_pair_index = index;
            let transfer_semantic = private_public(&transfer_public, &transition);
            assert_public_digest_factoring_on_every_boolean_row(
                transfer_semantic,
                &transfer,
                "transfer",
            );
            assert_public_digest_factoring_off_domain(transfer_semantic, "transfer");
        }

        let (withdrawal_request, withdrawal) = withdrawal_at(13);
        for index in [0, 13, 0x5_5555, 0xa_aaaa, (1 << 20) - 1] {
            let mut transition = withdrawal.public_statement;
            transition.live_snapshot.next_pair_index = index;
            let withdrawal_semantic = withdrawal_public(&withdrawal_request, &transition);
            assert_public_digest_factoring_on_every_boolean_row(
                withdrawal_semantic,
                &withdrawal,
                "withdrawal",
            );
            assert_public_digest_factoring_off_domain(withdrawal_semantic, "withdrawal");
        }
    }

    #[test]
    fn output_occupancy_and_append_afterstate_fail_closed() {
        let (public, compiled) = transfer_at(13);
        let lambda = lift_m31(M31(19));
        let chi = lift_m31(M31(23));
        let theta = lift_m31(M31(29));
        let helper =
            build_pool_v1_pair_forest_copy_helper_v1(&compiled.trace, 13, lambda, chi).unwrap();
        let row = OUTPUT_OCCUPANCY_ROW;
        let mut claims = claims_at(&compiled, &helper, row);
        claims[0] = QM31::ZERO;
        assert_ne!(
            evaluate_pool_v1_pair_forest_private_transfer_selected_constraint_composition_compiled_v1(
                &public,
                &compiled.public_statement,
                &claims,
                &boolean_point(row),
                lambda,
                chi,
                theta,
            )
            .unwrap(),
            QM31::ZERO
        );

        let mut bad = compiled.public_statement;
        bad.candidate_afterstate.next_frontier[0][0] =
            bad.candidate_afterstate.next_frontier[0][0].add(M31::ONE);
        assert_eq!(
            evaluate_pool_v1_pair_forest_private_transfer_selected_constraint_composition_compiled_v1(
                &public,
                &bad,
                &claims_at(&compiled, &helper, 0),
                &boolean_point(0),
                lambda,
                chi,
                theta,
            ),
            Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidAppendTransition)
        );
    }

    /// Translatability pass (2026-11-11): pinned form of `composition_parts`, kept
    /// verbatim as a differential oracle for the rewritten form.
    mod tp2_oracle {
        use super::*;

        #[allow(clippy::type_complexity)]
        fn composition_parts_old(
            public: SemanticPublic<'_>,
            claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
            point: &[QM31; 10],
            lambda: QM31,
            chi: QM31,
            theta: QM31,
        ) -> Result<
            (
                QM31,
                [QM31; 16],
                [QM31; STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS],
                QM31,
                QM31,
                QM31,
            ),
            PoolV1PairForestSemanticTerminalErrorV1,
        > {
            let invalid_amount = match public.withdrawal_amount {
                None => false,
                Some(amount) => amount == 0 || amount >= (1 << 30u32),
            };
            if invalid_amount {
                return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidPublicAmount);
            }
            validate_transition(public)?;
            let openings = StateOnlyPoseidonOpenings {
                z: core::array::from_fn(|column| selected_claim(claims, 0, column)),
                succ_z: core::array::from_fn(|column| selected_claim(claims, 1, column)),
                xor12_z: core::array::from_fn(|column| selected_claim(claims, 2, column)),
            };
            let mask_only = core::array::from_fn(|column| {
                selected_claim(
                    claims,
                    0,
                    POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1 + column,
                )
            });
            let selectors = Selectors::boxed_at_point(point);
            let poseidon =
                evaluate_state_only_poseidon_oracle_projected(&openings, &poseidon_selectors(&selectors));
            let semantic = semantic_packed(public, &openings, &selectors);
            let h1_z = selected_claim(claims, 0, SELECTED_H1_COLUMN);
            let copy = evaluate_with_selectors(
                &openings.z,
                h1_z,
                &selectors,
                lambda,
                chi,
                public.transition.live_snapshot.next_pair_index,
                copy_variant(public.variant),
            );
            let prepared_theta = PreparedQm31Multiplier::new(theta);
            let mut composition = copy.residual;
            for lane in semantic.into_iter().rev() {
                composition = prepared_theta.mul(composition).add(lane);
            }
            for lane in poseidon.into_iter().rev() {
                composition = prepared_theta.mul(composition).add(lane);
            }
            Ok((
                composition,
                openings.z,
                mask_only,
                selected_claim(claims, 0, SELECTED_G_COLUMN),
                h1_z,
                copy.active,
            ))
        }

        fn invalid_withdrawal_amount_old(withdrawal_amount: Option<u32>) -> bool {
            match withdrawal_amount {
                None => false,
                Some(amount) => amount == 0 || amount >= (1 << 30u32),
            }
        }

        #[test]
        fn amount_guard_helper_equals_pinned_expression() {
            let edges = [0u32, 1, 2, (1 << 30) - 2, (1 << 30) - 1, 1 << 30, (1 << 30) + 1, u32::MAX - 1, u32::MAX];
            assert_eq!(invalid_withdrawal_amount(None), invalid_withdrawal_amount_old(None));
            for amount in edges {
                assert_eq!(invalid_withdrawal_amount(Some(amount)), invalid_withdrawal_amount_old(Some(amount)));
            }
            let mut state = 0x5450_325f_414d_5400u64;
            for _ in 0..200_000 {
                state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                let amount = (state >> 32) as u32 >> ((state >> 8) & 3);
                assert_eq!(invalid_withdrawal_amount(Some(amount)), invalid_withdrawal_amount_old(Some(amount)));
            }
        }

        fn compare_at(public: SemanticPublic<'_>, state: &mut u64, cases: u32, boolean: bool) {
            for case in 0..cases {
                let mut claims = [QM31::ZERO; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1];
                for claim in claims.iter_mut() {
                    *claim = next_test_qm31(state);
                }
                let point = if boolean {
                    boolean_point((case as usize * 37) & 1023)
                } else {
                    core::array::from_fn(|_| next_test_qm31(state))
                };
                let lambda = next_test_qm31(state);
                let chi = next_test_qm31(state);
                let theta = if case == 0 { QM31::ZERO } else { next_test_qm31(state) };
                assert_eq!(
                    composition_parts(public, &claims, &point, lambda, chi, theta),
                    composition_parts_old(public, &claims, &point, lambda, chi, theta),
                    "case {case}"
                );
            }
        }

        #[test]
        fn rewritten_composition_parts_equals_pinned_form() {
            let mut state = 0x5450_325f_4350_0000u64;
            let (tpub, transfer) = transfer_at(13);
            let (wpub, withdrawal) = withdrawal_at(13);
            let mut bad = transfer.public_statement;
            bad.candidate_afterstate.next_frontier[0][0] =
                bad.candidate_afterstate.next_frontier[0][0].add(M31::ONE);
            // Valid transitions: 2 x 50,000 pseudo-random claim sets, half at Boolean points.
            compare_at(private_public(&tpub, &transfer.public_statement), &mut state, 25_000, false);
            compare_at(private_public(&tpub, &transfer.public_statement), &mut state, 25_000, true);
            compare_at(withdrawal_public(&wpub, &withdrawal.public_statement), &mut state, 25_000, false);
            compare_at(withdrawal_public(&wpub, &withdrawal.public_statement), &mut state, 25_000, true);
            // Failing transition, and every amount edge, alone and together with the failing
            // transition (error precedence).
            compare_at(private_public(&tpub, &bad), &mut state, 100, false);
            let mut wbad = withdrawal.public_statement;
            wbad.candidate_afterstate.next_frontier[0][0] =
                wbad.candidate_afterstate.next_frontier[0][0].add(M31::ONE);
            for amount in [0u32, 1, (1 << 30) - 1, 1 << 30, u32::MAX] {
                let mut p = wpub;
                p.amount = amount;
                compare_at(withdrawal_public(&p, &withdrawal.public_statement), &mut state, 50, false);
                compare_at(withdrawal_public(&p, &wbad), &mut state, 50, false);
            }
        }
    }
}

/// R0's width-29 view of this exact pair-forest terminal. No generic Spend
/// terminal, legacy transcript or legacy claim stride is selected here.
#[cfg(feature = "r0")]
pub mod r0 {
    use super::*;
    use alloc::vec::Vec;
    use aspis_core::field::WideExact;
    use aspis_core::state_only_prefix::r0::{Challenges, Error, PointClaims};

    #[derive(Clone, Copy)]
    pub enum Public<'a> {
        Transfer(
            &'a PoolV1PrivateTransferPublicV1,
            &'a PoolV1PairLatePublicStatementV1,
        ),
        Withdrawal(
            &'a PoolV1WithdrawalPublicV1,
            &'a PoolV1PairLatePublicStatementV1,
        ),
    }
    impl<'a> Public<'a> {
        fn semantic(self) -> SemanticPublic<'a> {
            match self {
                Self::Transfer(public, transition) => private_public(public, transition),
                Self::Withdrawal(public, transition) => withdrawal_public(public, transition),
            }
        }
        pub fn transition(self) -> &'a PoolV1PairLatePublicStatementV1 {
            self.semantic().transition
        }
        /// SPEC §9 declaration order, followed by an appended binding tail:
        /// pool (32 bytes), deployment domain (32 bytes), one has-destination
        /// byte (1 iff withdrawal), then the withdrawal destination token
        /// account (32 bytes) iff present. These are hashed into the
        /// transcript through these bytes. The source sequence number and the
        /// source current root are still not serialized and not hashed here.
        /// Existing reject-only public guards remain in the terminal.
        pub fn public_bytes(self) -> Result<Vec<u8>, Error> {
            #[inline(always)]
            fn fields(out: &mut Vec<u8>, values: &[M31]) -> Result<(), Error> {
                let start = out.len();
                let need = values.len() * 4;
                out.resize(start + need, 0);
                let dst = &mut out[start..start + need];
                for (i, value) in values.iter().enumerate() {
                    if value.0 >= aspis_core::field::P {
                        return Err(Error::Public);
                    }
                    dst[4 * i..4 * i + 4].copy_from_slice(&value.0.to_le_bytes());
                }
                Ok(())
            }
            // The fixed width is checked at both call sites. Explicit calls
            // avoid nested frontier loops during source extraction.
            fn frontier(out: &mut Vec<u8>, values: &[Digest; 20]) -> Result<(), Error> {
                fields(out, &values[0])?;
                fields(out, &values[1])?;
                fields(out, &values[2])?;
                fields(out, &values[3])?;
                fields(out, &values[4])?;
                fields(out, &values[5])?;
                fields(out, &values[6])?;
                fields(out, &values[7])?;
                fields(out, &values[8])?;
                fields(out, &values[9])?;
                fields(out, &values[10])?;
                fields(out, &values[11])?;
                fields(out, &values[12])?;
                fields(out, &values[13])?;
                fields(out, &values[14])?;
                fields(out, &values[15])?;
                fields(out, &values[16])?;
                fields(out, &values[17])?;
                fields(out, &values[18])?;
                fields(out, &values[19])?;
                Ok(())
            }
            let p = self.semantic();
            crate::pool_v1::payment_relation::validate_fee(p.fee_amount, &p.fee_payout_token_account).map_err(|_| Error::Public)?;
            let mut out = Vec::with_capacity(1600);
            out.push(match p.variant {
                CompiledVariant::PrivateTransfer => 0,
                CompiledVariant::Withdrawal => 1,
            });
            fields(&mut out, &p.anchor)?;
            fields(&mut out, &p.nullifier)?;
            fields(&mut out, &[p.asset_id])?;
            out.push(u8::from(p.recipient.is_some()));
            if let Some(value) = p.recipient {
                fields(&mut out, &value)?;
            }
            fields(&mut out, &p.change)?;
            out.push(u8::from(p.withdrawal_amount.is_some()));
            if let Some(value) = p.withdrawal_amount {
                fields(&mut out, &[M31(value)])?;
            }
            let source = p.transition.live_snapshot;
            let after = p.transition.candidate_afterstate;
            out.extend_from_slice(&source.next_pair_index.to_le_bytes());
            frontier(&mut out, &source.frontier)?;
            fields(&mut out, &after.next_root)?;
            frontier(&mut out, &after.next_frontier)?;
            out.extend_from_slice(&p.pool);
            out.extend_from_slice(&p.deployment_domain);
            out.push(u8::from(p.destination.is_some()));
            if let Some(destination) = p.destination {
                out.extend_from_slice(&destination);
            }
            out.extend_from_slice(&p.fee_amount.to_le_bytes());
            out.extend_from_slice(&p.fee_payout_token_account);
            out.extend_from_slice(&p.delivery_digest);
            // The payment's anchor sequence, exactly as in the payment (u64 LE), last.
            out.extend_from_slice(&p.anchor_sequence.to_le_bytes());
            Ok(out)
        }
        /// Fast K path. D is deliberately absent from the terminal formula,
        /// but its three claims remain in the width-29 opening statement.
        #[inline(never)]
        pub fn terminal_v2(self, claims: &[[QM31;29];3], alpha: &[QM31;10],
            c: &Challenges, wide: &[aspis_core::field::WideExact;15])
            -> Result<aspis_core::field::WideExact,Error> {
            use aspis_core::field::WideExact as E;
            let selected = core::array::from_fn(|i| claims[i / 28][i % 28]);
            let (composition, _, _, g, h, active) = super::composition_pair(
                self.semantic(), &selected, alpha, c.lambda, c.chi, wide[12].c0(), wide[12].c1(), wide[13].c1(), wide[14].c1())
                .map_err(|_| Error::Public)?;
            let mut eq = E::ONE;
            for i in 0..10 {
                let x = alpha[i];
                let factor = E::from_qm31(QM31::ONE.sub(x))
                    .add(wide[i].mul_qm31(x.add(x).sub(QM31::ONE)));
                eq = eq.mul(factor);
            }
            let mu = wide[10];
            let coefficient = mu.add(mu.mul(mu).mul_qm31(QM31::ONE.sub(active)));
            Ok(eq.mul(composition).add(coefficient.mul(E::new(h,g))))
        }
        pub fn terminal_qm31(
            self,
            claims: &[[QM31; 29]; 3],
            alpha: &[QM31; 10],
            c: &Challenges,
        ) -> Result<QM31, Error> {
            let selected = core::array::from_fn(|i| claims[i / 28][i % 28]);
            terminal_parts(
                self.semantic(),
                &selected,
                alpha,
                c.lambda,
                c.chi,
                c.theta,
                &c.zc,
                c.mu,
            )
            .map(|parts| parts.0)
            .map_err(|_| Error::Public)
        }
        /// Extend the existing polynomial evaluator to E without narrowing
        /// adversarial E claims. At fixed K coordinates, substituting
        /// c0+t*c1 for every claim gives degree <=25: the Poseidon evaluator
        /// has two consecutive fifth powers (5*5); Copy has four affine
        /// denominators times H1 (degree 5), and degree 9 after the four
        /// denominators multiply the row constraint (muted copy constraint,
        /// see `copy_residual` in pair_forest_copy_terminal.rs); the other families have degree
        /// <=3. Selectors, theta, mu and equality weights are constants here.
        /// Hence 26 K evaluations determine its value at t=v exactly.
        /// This is polynomial base extension, not a probabilistic identity
        /// test. The honest K path requires only one terminal evaluation.
        pub fn terminal(
            self,
            claims: &PointClaims,
            alpha: &[QM31; 10],
            c: &Challenges,
        ) -> Result<WideExact, Error> {
            if claims.iter().flatten().all(|x| x.c1() == QM31::ZERO) {
                let values = terminal_values(claims, None);
                return self
                    .terminal_qm31(&values, alpha, c)
                    .map(WideExact::from_qm31);
            }
            let mut total = WideExact::ZERO;
            for i in 0..26u32 {
                let values = terminal_values(claims, Some(M31(i)));
                let value = self.terminal_qm31(&values, alpha, c)?;
                let mut numerator = WideExact::ONE;
                let mut denominator = M31::ONE;
                for j in 0..26u32 {
                    if i == j {
                        continue;
                    }
                    numerator =
                        numerator.mul(WideExact::V.sub(WideExact::from_qm31(lift_m31(M31(j)))));
                    denominator = denominator.mul(M31(i).sub(M31(j)));
                }
                total = total.add(numerator.mul_qm31(value.mul_m31(denominator.inv())));
            }
            Ok(total)
        }
    }
    // Isolate the 87 K values in one small frame; arithmetic is unchanged.
    #[inline(never)]
    fn terminal_values(claims: &PointClaims, t: Option<M31>) -> [[QM31;29];3] {
        let mut values=[[QM31::ZERO;29];3];
        for p in 0..3 {for l in 0..29 {
            let x=claims[p][l];
            values[p][l]=match t {None=>x.c0(),Some(t)=>x.c0().add(x.c1().mul_m31(t))};
        }}
        values
    }

}


#[cfg(all(test, feature = "r0"))]
mod public_serializer_tests {
    use super::*;
    use crate::pool_v1::{PoolV1PairLiveSnapshotV1, PoolV1PairVerifiedAfterstateV1};
    use alloc::vec::Vec;
    use aspis_core::{field::P, state_only_prefix::r0::Error};

    fn digest(seed: u32) -> Digest {
        core::array::from_fn(|limb| M31(seed + limb as u32))
    }

    fn fixture() -> (
        PoolV1PrivateTransferPublicV1,
        PoolV1WithdrawalPublicV1,
        PoolV1PairLatePublicStatementV1,
    ) {
        let transfer = PoolV1PrivateTransferPublicV1 {
            fee_amount: 0,
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            pool: [1; 32],
            deployment_domain: [2; 32],
            anchor_sequence: 3,
            anchor_root: digest(10),
            nullifier: digest(20),
            asset_id: M31(30),
            recipient_commitment: digest(40),
            change_commitment: digest(50),
        };
        let withdrawal = PoolV1WithdrawalPublicV1 {
            fee_amount: 0,
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            pool: transfer.pool,
            deployment_domain: transfer.deployment_domain,
            anchor_sequence: transfer.anchor_sequence,
            anchor_root: transfer.anchor_root,
            nullifier: transfer.nullifier,
            asset_id: transfer.asset_id,
            amount: 61,
            destination_token_account: [7; 32],
            change_commitment: transfer.change_commitment,
        };
        let transition = PoolV1PairLatePublicStatementV1 {
            live_snapshot: PoolV1PairLiveSnapshotV1 {
                pool: transfer.pool,
                deployment_domain: transfer.deployment_domain,
                sequence: 8,
                next_pair_index: 0x0102_0304_0506_0708,
                current_root: digest(70),
                frontier: core::array::from_fn(|row| digest(100 + 8 * row as u32)),
            },
            candidate_afterstate: PoolV1PairVerifiedAfterstateV1 {
                next_pair_index: 9,
                next_root: digest(300),
                next_frontier: core::array::from_fn(|row| digest(400 + 8 * row as u32)),
            },
        };
        (transfer, withdrawal, transition)
    }

    // Retain the previous loop implementation as a differential oracle. The
    // fixture performs no proof generation or Merkle-tree construction.
    // This is the frozen (4bb3b3f) layout verbatim, without the binding tail.
    fn old_layout_reference(public: r0::Public<'_>) -> Result<Vec<u8>, Error> {
        fn fields(out: &mut Vec<u8>, values: &[M31]) -> Result<(), Error> {
            for value in values {
                if value.0 >= P {
                    return Err(Error::Public);
                }
                out.extend_from_slice(&value.0.to_le_bytes());
            }
            Ok(())
        }
        let p = match public {
            r0::Public::Transfer(p, t) => private_public(p, t),
            r0::Public::Withdrawal(p, t) => withdrawal_public(p, t),
        };
        let mut out = Vec::new();
        out.push(match p.variant {
            CompiledVariant::PrivateTransfer => 0,
            CompiledVariant::Withdrawal => 1,
        });
        fields(&mut out, &p.anchor)?;
        fields(&mut out, &p.nullifier)?;
        fields(&mut out, &[p.asset_id])?;
        out.push(u8::from(p.recipient.is_some()));
        if let Some(value) = p.recipient {
            fields(&mut out, &value)?;
        }
        fields(&mut out, &p.change)?;
        out.push(u8::from(p.withdrawal_amount.is_some()));
        if let Some(value) = p.withdrawal_amount {
            fields(&mut out, &[M31(value)])?;
        }
        let source = p.transition.live_snapshot;
        let after = p.transition.candidate_afterstate;
        out.extend_from_slice(&source.next_pair_index.to_le_bytes());
        for digest in &source.frontier {
            fields(&mut out, digest)?;
        }
        fields(&mut out, &after.next_root)?;
        for digest in &after.next_frontier {
            fields(&mut out, digest)?;
        }
        Ok(out)
    }

    // The frozen layout followed by the appended binding tail, written from
    // the public input structs rather than from SemanticPublic.
    fn loop_reference(public: r0::Public<'_>) -> Result<Vec<u8>, Error> {
        let mut out = old_layout_reference(public)?;
        let (pool, domain, destination) = match public {
            r0::Public::Transfer(p, _) => (p.pool, p.deployment_domain, None),
            r0::Public::Withdrawal(p, _) => {
                (p.pool, p.deployment_domain, Some(p.destination_token_account))
            }
        };
        out.extend_from_slice(&pool);
        out.extend_from_slice(&domain);
        out.push(u8::from(destination.is_some()));
        if let Some(destination) = destination {
            out.extend_from_slice(&destination);
        }
        let (amount, payout, delivery, sequence) = match public {
            r0::Public::Transfer(p, _) => (p.fee_amount, p.fee_payout_token_account, p.delivery_digest, p.anchor_sequence),
            r0::Public::Withdrawal(p, _) => (p.fee_amount, p.fee_payout_token_account, p.delivery_digest, p.anchor_sequence),
        };
        crate::pool_v1::payment_relation::validate_fee(amount, &payout).map_err(|_| Error::Public)?;
        out.extend_from_slice(&amount.to_le_bytes()); out.extend_from_slice(&payout);
        out.extend_from_slice(&delivery);
        out.extend_from_slice(&sequence.to_le_bytes());
        Ok(out)
    }

    // Frozen §9 lengths without the binding tail (transfer, withdrawal).
    const OLD_TRANSFER_BYTES: usize = 1455;
    const OLD_WITHDRAWAL_BYTES: usize = 1427;
    // With pool[32] || deployment_domain[32] || has_destination[1]
    // || destination[32] iff withdrawal.
    const TRANSFER_BYTES: usize = OLD_TRANSFER_BYTES + 32 + 32 + 1 + 76;
    const WITHDRAWAL_BYTES: usize = OLD_WITHDRAWAL_BYTES + 32 + 32 + 1 + 32 + 76;

    fn rejects_like_reference(public: r0::Public<'_>) {
        assert_eq!(loop_reference(public), Err(Error::Public));
        assert_eq!(public.public_bytes(), Err(Error::Public));
    }

    #[test]
    fn explicit_frontiers_match_loop_serializer_for_both_variants() {
        let (transfer, withdrawal, mut transition) = fixture();
        for index in [0, 1, (1 << 20) - 1, u64::MAX] {
            transition.live_snapshot.next_pair_index = index;
            let variants = [
                r0::Public::Transfer(&transfer, &transition),
                r0::Public::Withdrawal(&withdrawal, &transition),
            ];
            for (variant, public) in variants.into_iter().enumerate() {
                let actual = public.public_bytes().unwrap();
                assert_eq!(actual, loop_reference(public).unwrap());
                assert_eq!(actual[0], variant as u8);
                assert_eq!(
                    actual.len(),
                    if variant == 0 { TRANSFER_BYTES } else { WITHDRAWAL_BYTES }
                );
            }
        }
    }

    #[test]
    fn explicit_frontiers_reject_each_noncanonical_serialized_field() {
        let (transfer, withdrawal, transition) = fixture();
        for bad in [P, u32::MAX] {
            for limb in 0..DIGEST_ELEMS {
                for field in 0..4 {
                    let mut p = transfer;
                    match field {
                        0 => p.anchor_root[limb] = M31(bad),
                        1 => p.nullifier[limb] = M31(bad),
                        2 => p.recipient_commitment[limb] = M31(bad),
                        _ => p.change_commitment[limb] = M31(bad),
                    }
                    rejects_like_reference(r0::Public::Transfer(&p, &transition));
                }
                for field in 0..3 {
                    let mut p = withdrawal;
                    match field {
                        0 => p.anchor_root[limb] = M31(bad),
                        1 => p.nullifier[limb] = M31(bad),
                        _ => p.change_commitment[limb] = M31(bad),
                    }
                    rejects_like_reference(r0::Public::Withdrawal(&p, &transition));
                }
                let mut t = transition;
                t.candidate_afterstate.next_root[limb] = M31(bad);
                rejects_like_reference(r0::Public::Transfer(&transfer, &t));
                rejects_like_reference(r0::Public::Withdrawal(&withdrawal, &t));
                for row in 0..20 {
                    for after in [false, true] {
                        let mut t = transition;
                        if after {
                            t.candidate_afterstate.next_frontier[row][limb] = M31(bad);
                        } else {
                            t.live_snapshot.frontier[row][limb] = M31(bad);
                        }
                        rejects_like_reference(r0::Public::Transfer(&transfer, &t));
                        rejects_like_reference(r0::Public::Withdrawal(&withdrawal, &t));
                    }
                }
            }
            let mut p = transfer;
            p.asset_id = M31(bad);
            rejects_like_reference(r0::Public::Transfer(&p, &transition));
            let mut p = withdrawal;
            p.asset_id = M31(bad);
            rejects_like_reference(r0::Public::Withdrawal(&p, &transition));
            p = withdrawal;
            p.amount = bad;
            rejects_like_reference(r0::Public::Withdrawal(&p, &transition));
        }
    }

    #[test]
    fn binding_tail_lengths_are_exact_for_both_variants() {
        assert_eq!(TRANSFER_BYTES, 1596);
        assert_eq!(WITHDRAWAL_BYTES, 1600);
        let (transfer, withdrawal, transition) = fixture();
        let t = r0::Public::Transfer(&transfer, &transition).public_bytes().unwrap();
        let w = r0::Public::Withdrawal(&withdrawal, &transition).public_bytes().unwrap();
        assert_eq!(t.len(), 1596);
        assert_eq!(w.len(), 1600);
        // Transfer tail: pool, domain, has_destination = 0, no destination.
        assert_eq!(&t[1455..1487], &[1; 32]);
        assert_eq!(&t[1487..1519], &[2; 32]);
        assert_eq!(t[1519], 0);
        // Withdrawal tail: pool, domain, has_destination = 1, destination.
        assert_eq!(&w[1427..1459], &[1; 32]);
        assert_eq!(&w[1459..1491], &[2; 32]);
        assert_eq!(w[1491], 1);
        assert_eq!(&w[1492..1524], &[7; 32]);
        assert_eq!(&t[1520..1588], &[0; 68]);
        assert_eq!(&t[1588..], &3u64.to_le_bytes());
        assert_eq!(&w[1524..1592], &[0; 68]);
        assert_eq!(&w[1592..], &3u64.to_le_bytes());
        // Changing only anchor_sequence changes the public bytes (and so the transcript) in both variants.
        let mut t2 = transfer; t2.anchor_sequence ^= 1;
        let mut w2 = withdrawal; w2.anchor_sequence ^= 1;
        assert_ne!(r0::Public::Transfer(&t2, &transition).public_bytes().unwrap(), t);
        assert_ne!(r0::Public::Withdrawal(&w2, &transition).public_bytes().unwrap(), w);
    }

    #[test]
    fn withdrawal_destination_changes_public_bytes() {
        let (_, withdrawal, transition) = fixture();
        let base = r0::Public::Withdrawal(&withdrawal, &transition).public_bytes().unwrap();
        for (byte, value) in [(0, 8), (17, 0), (31, 0xff)] {
            let mut changed = withdrawal;
            changed.destination_token_account[byte] = value;
            let bytes = r0::Public::Withdrawal(&changed, &transition).public_bytes().unwrap();
            assert_ne!(bytes, base);
            assert_eq!(bytes.len(), base.len());
            assert_eq!(bytes[..1492], base[..1492]);
        }
    }

    #[test]
    fn pool_and_deployment_domain_change_public_bytes_for_both_variants() {
        let (transfer, withdrawal, transition) = fixture();
        let t0 = r0::Public::Transfer(&transfer, &transition).public_bytes().unwrap();
        let w0 = r0::Public::Withdrawal(&withdrawal, &transition).public_bytes().unwrap();
        for field in 0..2 {
            for byte in [0, 31] {
                let mut t = transfer;
                let mut w = withdrawal;
                if field == 0 {
                    t.pool[byte] ^= 0x80;
                    w.pool[byte] ^= 0x80;
                } else {
                    t.deployment_domain[byte] ^= 0x80;
                    w.deployment_domain[byte] ^= 0x80;
                }
                let t1 = r0::Public::Transfer(&t, &transition).public_bytes().unwrap();
                let w1 = r0::Public::Withdrawal(&w, &transition).public_bytes().unwrap();
                assert_ne!(t1, t0);
                assert_ne!(w1, w0);
                // Only the appended tail moves; the frozen prefix is unchanged.
                assert_eq!(t1[..OLD_TRANSFER_BYTES], t0[..OLD_TRANSFER_BYTES]);
                assert_eq!(w1[..OLD_WITHDRAWAL_BYTES], w0[..OLD_WITHDRAWAL_BYTES]);
            }
        }
    }

    #[test]
    fn frozen_layout_prefix_is_unchanged() {
        use sha2::{Digest as _, Sha256};
        // SHA-256 of the frozen (4bb3b3f) public_bytes for this fixture,
        // computed once by running the frozen r0::Public::public_bytes and pinned.
        const TRANSFER_PREFIX_SHA256: &str = "b47ffcf2df84a8e21f500de3e726cc25537d525629c1d034a3c8a5e744339db6";
        const WITHDRAWAL_PREFIX_SHA256: &str = "8a4ccb41d781aea403c268ee029749ccc1bdd7aac193988a5d6c06d1986eeb7f";
        fn hex(bytes: &[u8]) -> alloc::string::String {
            use core::fmt::Write as _;
            let mut s = alloc::string::String::new();
            for b in Sha256::digest(bytes) {
                write!(s, "{b:02x}").unwrap();
            }
            s
        }
        let (transfer, withdrawal, transition) = fixture();
        let t = r0::Public::Transfer(&transfer, &transition);
        let w = r0::Public::Withdrawal(&withdrawal, &transition);
        let (old_t, old_w) = (old_layout_reference(t).unwrap(), old_layout_reference(w).unwrap());
        assert_eq!(old_t.len(), OLD_TRANSFER_BYTES);
        assert_eq!(old_w.len(), OLD_WITHDRAWAL_BYTES);
        let (new_t, new_w) = (t.public_bytes().unwrap(), w.public_bytes().unwrap());
        assert_eq!(&new_t[..OLD_TRANSFER_BYTES], &old_t[..]);
        assert_eq!(&new_w[..OLD_WITHDRAWAL_BYTES], &old_w[..]);
        assert_eq!(hex(&new_t[..OLD_TRANSFER_BYTES]), TRANSFER_PREFIX_SHA256);
        assert_eq!(hex(&new_w[..OLD_WITHDRAWAL_BYTES]), WITHDRAWAL_PREFIX_SHA256);
    }
}

/// Differential test of `reconstruct_10` against the frozen body (pair_forest_semantic_terminal.rs
/// 184-190).
#[cfg(test)]
mod counted_loop_form {
    use super::*;
    fn old(view: &[QM31; 16]) -> QM31 {
        view[..9]
            .iter()
            .rev()
            .fold(view[9], |acc, bit| acc.add(acc).add(*bit))
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    /// A QM31 value from four canonical limbs, with the edges 0, 1 and p - 1 among them.
    fn q(s: &mut u64) -> QM31 {
        let mut b = [0u8; 16];
        for k in 0..4 { let v = match next(s) % 8 { 0 => 0, 1 => 1, 2 => 0x7fff_fffe, _ => (next(s) as u32) % 0x7fff_ffff }; b[4 * k..4 * k + 4].copy_from_slice(&v.to_le_bytes()); }
        QM31::from_le_bytes(&b).unwrap()
    }
    #[test]
    fn same_result() {
        let mut s = 25u64;
        for _ in 0..5_000 {
            let mut v = [QM31::ZERO; 16];
            for x in v.iter_mut() { *x = q(&mut s); }
            assert_eq!(reconstruct_10(&v), old(&v));
        }
    }
}

/// Differential test of `composition_parts` against its frozen body (commit 3d700effcabe,
/// pair_forest_semantic_terminal.rs 1243-1308, with its attribute on 1242). The frozen body is kept verbatim; adapted
/// only by its name. Both bodies call the same shipped helpers (`validate_transition`, `selected_claim`,
/// `Selectors::boxed_at_point`, `evaluate_state_only_poseidon_oracle_projected`, `semantic_packed`,
/// `evaluate_with_selectors`). The complete result is compared: the six returned values or the error value.
#[cfg(test)]
mod differential_composition_parts {
    extern crate std;
    use super::*;
    use crate::pool_v1::{PoolV1PairLiveSnapshotV1, PoolV1PairVerifiedAfterstateV1};
    use aspis_core::field::P;

    #[allow(clippy::type_complexity)]
    fn frozen_composition_parts(
        public: SemanticPublic<'_>,
        claims: &[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1],
        point: &[QM31; 10],
        lambda: QM31,
        chi: QM31,
        theta: QM31,
    ) -> Result<
        (
            QM31,
            [QM31; 16],
            [QM31; STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS],
            QM31,
            QM31,
            QM31,
        ),
        PoolV1PairForestSemanticTerminalErrorV1,
    > {
        let invalid_amount = invalid_withdrawal_amount(public.withdrawal_amount);
        if invalid_amount {
            return Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidPublicAmount);
        }
        validate_transition(public)?;
        let openings = StateOnlyPoseidonOpenings {
            z: core::array::from_fn(|column| selected_claim(claims, 0, column)),
            succ_z: core::array::from_fn(|column| selected_claim(claims, 1, column)),
            xor12_z: core::array::from_fn(|column| selected_claim(claims, 2, column)),
        };
        let mask_only = core::array::from_fn(|column| {
            selected_claim(
                claims,
                0,
                POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1 + column,
            )
        });
        let selectors = Selectors::boxed_at_point(point);
        let poseidon =
            evaluate_state_only_poseidon_oracle_projected(&openings, &poseidon_selectors(&selectors));
        let semantic = semantic_packed(public, &openings, &selectors);
        let h1_z = selected_claim(claims, 0, SELECTED_H1_COLUMN);
        let copy = evaluate_with_selectors(
            &openings.z,
            h1_z,
            &selectors,
            lambda,
            chi,
            public.transition.live_snapshot.next_pair_index,
            copy_variant(public.variant),
        );
        let prepared_theta = PreparedQm31Multiplier::new(theta);
        let mut composition = copy.residual;
        for index in (0..semantic.len()).rev() {
            composition = prepared_theta.mul(composition).add(semantic[index]);
        }
        for index in (0..poseidon.len()).rev() {
            composition = prepared_theta.mul(composition).add(poseidon[index]);
        }
        Ok((
            composition,
            openings.z,
            mask_only,
            selected_claim(claims, 0, SELECTED_G_COLUMN),
            h1_z,
            copy.active,
        ))
    }

    /// splitmix64 with a fixed seed.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        /// A canonical M31 limb: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn limb(&mut self) -> u32 {
            match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            }
        }
        fn qm31(&mut self) -> QM31 {
            QM31 {
                c0: CM31 { a: M31(self.limb()), b: M31(self.limb()) },
                c1: CM31 { a: M31(self.limb()), b: M31(self.limb()) },
            }
        }
        fn digest(&mut self) -> Digest {
            core::array::from_fn(|_| M31(self.limb()))
        }
        fn bytes32(&mut self) -> [u8; 32] {
            core::array::from_fn(|_| self.next() as u8)
        }
        /// An append index: an edge (0, 1, 2, 3, 2^19 - 1, 2^19, 2^20 - 2, 2^20 - 1) or uniform below 2^20.
        fn index(&mut self) -> u64 {
            const EDGES: [u64; 8] = [0, 1, 2, 3, (1 << 19) - 1, 1 << 19, (1 << 20) - 2, (1 << 20) - 1];
            if self.next() % 2 == 0 {
                EDGES[(self.next() % 8) as usize]
            } else {
                self.next() % POOL_V1_PAIR_CAPACITY
            }
        }
    }

    /// A transition that the frozen `validate_transition` accepts, built independently of it: the carry level holds
    /// the new node (not checked), lower levels and levels with a zero index bit hold the empty roots, the others the
    /// source frontier.
    fn valid_transition(rng: &mut Rng, index: u64) -> PoolV1PairLatePublicStatementV1 {
        let (pool, domain) = (rng.bytes32(), rng.bytes32());
        let frontier: [Digest; 20] = core::array::from_fn(|_| rng.digest());
        let carry = (index.trailing_ones() as usize).min(20);
        let next_frontier = core::array::from_fn(|level| {
            if level == carry {
                rng.digest()
            } else if level < carry || (index >> level) & 1 == 0 {
                empty_root(level)
            } else {
                frontier[level]
            }
        });
        PoolV1PairLatePublicStatementV1 {
            live_snapshot: PoolV1PairLiveSnapshotV1 {
                pool,
                deployment_domain: domain,
                sequence: index,
                next_pair_index: index,
                current_root: rng.digest(),
                frontier,
            },
            candidate_afterstate: PoolV1PairVerifiedAfterstateV1 {
                next_pair_index: index + 1,
                next_root: rng.digest(),
                next_frontier,
            },
        }
    }

    /// One way to break a valid transition (0: none), each a distinct check of `validate_transition`.
    fn corrupt(rng: &mut Rng, t: &mut PoolV1PairLatePublicStatementV1, kind: u64) {
        let s = &mut t.live_snapshot;
        let a = &mut t.candidate_afterstate;
        match kind {
            0 => {}
            1 => s.pool[(rng.next() % 32) as usize] ^= 1 << (rng.next() % 8),
            2 => s.deployment_domain[(rng.next() % 32) as usize] ^= 1 << (rng.next() % 8),
            3 => s.sequence = s.sequence.wrapping_add(1 + rng.next() % 3),
            4 => {
                let v = [POOL_V1_PAIR_CAPACITY, POOL_V1_PAIR_CAPACITY + 1, u64::MAX - 1, u64::MAX][(rng.next() % 4) as usize];
                s.sequence = v;
                s.next_pair_index = v;
                a.next_pair_index = v.wrapping_add(1);
            }
            5 => a.next_pair_index = [s.next_pair_index, s.next_pair_index + 2, 0, u64::MAX][(rng.next() % 4) as usize],
            _ => {
                // One frontier level changed; at the carry level the change is accepted.
                let level = (rng.next() % 20) as usize;
                a.next_frontier[level][(rng.next() % 8) as usize].0 ^= 1;
            }
        }
    }

    fn public<'a>(
        rng: &mut Rng,
        transition: &'a PoolV1PairLatePublicStatementV1,
        withdrawal: bool,
        amount: u32,
    ) -> SemanticPublic<'a> {
        SemanticPublic {
            variant: if withdrawal { CompiledVariant::Withdrawal } else { CompiledVariant::PrivateTransfer },
            pool: transition.live_snapshot.pool,
            deployment_domain: transition.live_snapshot.deployment_domain,
            anchor: rng.digest(),
            nullifier: rng.digest(),
            asset_id: M31(rng.limb()),
            recipient: if withdrawal { None } else { Some(rng.digest()) },
            change: rng.digest(),
            withdrawal_amount: if withdrawal { Some(amount) } else { None },
            fee_amount: 0,
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            anchor_sequence: 42,
            destination: if withdrawal { Some(rng.bytes32()) } else { None },
            transition,
        }
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0xc0b0_5171_0000_0003);
        let mut cases = 0usize;
        // [ok, InvalidPublicAmount, InvalidAppendTransition]
        let mut outcomes = [0usize; 3];
        let mut run = |rng: &mut Rng, public: SemanticPublic<'_>| {
            let claims = core::array::from_fn(|_| rng.qm31());
            let point = core::array::from_fn(|_| rng.qm31());
            let (lambda, chi, theta) = (rng.qm31(), rng.qm31(), rng.qm31());
            let new = composition_parts(public, &claims, &point, lambda, chi, theta);
            let old = frozen_composition_parts(public, &claims, &point, lambda, chi, theta);
            assert_eq!(new, old, "claims {claims:?} point {point:?} lambda {lambda:?} chi {chi:?} theta {theta:?}");
            outcomes[match new {
                Ok(_) => 0,
                Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidPublicAmount) => 1,
                Err(PoolV1PairForestSemanticTerminalErrorV1::InvalidAppendTransition) => 2,
            }] += 1;
        };
        // Withdrawal amounts at and around both bounds, on valid and on broken transitions.
        for amount in [0u32, 1, 2, (1 << 30) - 2, (1 << 30) - 1, 1 << 30, (1 << 30) + 1, u32::MAX] {
            for kind in 0..7 {
                let index = rng.index();
                let mut t = valid_transition(&mut rng, index);
                corrupt(&mut rng, &mut t, kind);
                let p = public(&mut rng, &t, true, amount);
                run(&mut rng, p);
                cases += 1;
            }
        }
        // Every append index edge and every transition check, both variants.
        for index in [0u64, 1, 2, 3, 7, (1 << 19) - 1, 1 << 19, (1 << 20) - 2, (1 << 20) - 1] {
            for kind in 0..7 {
                for withdrawal in [false, true] {
                    let mut t = valid_transition(&mut rng, index);
                    corrupt(&mut rng, &mut t, kind);
                    let amount = 1 + (rng.next() % ((1 << 30) - 1)) as u32;
                    let p = public(&mut rng, &t, withdrawal, amount);
                    run(&mut rng, p);
                    cases += 1;
                }
            }
        }
        // Random inputs: two thirds on valid transitions (the composition is computed), the rest broken.
        for n in 0..40_000u64 {
            let index = rng.index();
            let mut t = valid_transition(&mut rng, index);
            let kind = if n % 3 == 2 { 1 + rng.next() % 6 } else { 0 };
            corrupt(&mut rng, &mut t, kind);
            let withdrawal = rng.next() % 2 == 0;
            let amount = if rng.next() % 8 == 0 { [0, 1 << 30, u32::MAX][(rng.next() % 3) as usize] } else { 1 + (rng.next() % ((1 << 30) - 1)) as u32 };
            let p = public(&mut rng, &t, withdrawal, amount);
            run(&mut rng, p);
            cases += 1;
        }
        assert_eq!(cases, 8 * 7 + 9 * 7 * 2 + 40_000);
        assert!(outcomes[0] > 20_000 && outcomes[1] > 1_000 && outcomes[2] > 5_000, "{outcomes:?}");
        std::println!(
            "differential_composition_parts: {cases} cases (ok {}, InvalidPublicAmount {}, InvalidAppendTransition {}), {} ms",
            outcomes[0],
            outcomes[1],
            outcomes[2],
            start.elapsed().as_millis()
        );
    }
}

/// pv-aspis-r3d: differential test of `public_digest_lanes` (shift amount spelled `level as u32`) against its
/// body at 4e8dec876c7 (lines 626-711 there), kept verbatim below as `public_digest_lanes_pin`.
#[cfg(test)]
mod pv_aspis_r3d_public_digest_lanes {
    use super::*;
    use crate::pool_v1::{PoolV1PairLiveSnapshotV1, PoolV1PairVerifiedAfterstateV1};

    fn public_digest_lanes_pin(
        public: SemanticPublic<'_>,
        openings: &StateOnlyPoseidonOpenings,
        selectors: &Selectors,
    ) -> [QM31; DIGEST_ELEMS] {
        let mut digests = [QM31::ZERO; DIGEST_ELEMS];
        add_digest_binding(
            &mut digests,
            selectors.row(56 * 16 + 11),
            &openings.z,
            0,
            &public.anchor,
            false,
        );
        add_digest_binding(
            &mut digests,
            selectors.row(26 * 16 + 11),
            &openings.z,
            0,
            &public.nullifier,
            false,
        );
        if let Some(recipient) = public.recipient {
            add_digest_binding(
                &mut digests,
                selectors.row(29 * 16 + 11),
                &openings.z,
                0,
                &recipient,
                false,
            );
        }
        add_digest_binding(
            &mut digests,
            selectors.row(32 * 16 + 11),
            &openings.z,
            0,
            &public.change,
            false,
        );

        let source = public.transition.live_snapshot;
        let after = public.transition.candidate_afterstate;
        for level in 0..20 {
            let block = 34 + level;
            if ((source.next_pair_index >> level) & 1) == 0 {
                add_digest_binding(
                    &mut digests,
                    selectors.row(block * 16),
                    &openings.z,
                    RATE,
                    &empty_root(level),
                    true,
                );
            } else {
                add_digest_binding(
                    &mut digests,
                    selectors.row(block * 16 + 12),
                    &openings.z,
                    0,
                    &source.frontier[level],
                    false,
                );
            }
        }
        add_digest_binding(
            &mut digests,
            selectors.row(53 * 16 + 11),
            &openings.z,
            0,
            &after.next_root,
            false,
        );
        let carry = bounded_append_carry(source.next_pair_index);
        if carry < 20 {
            add_digest_binding(
                &mut digests,
                selectors.row((33 + carry) * 16 + 11),
                &openings.z,
                0,
                &after.next_frontier[carry],
                false,
            );
        }
        digests
    }

    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    fn m(s: &mut u64) -> M31 { M31(match next(s) % 8 { 0 => 0, 1 => 1, 2 => 0x7fff_fffe, _ => (next(s) as u32) % 0x7fff_ffff }) }
    fn q(s: &mut u64) -> QM31 { QM31 { c0: CM31::new(m(s), m(s)), c1: CM31::new(m(s), m(s)) } }
    fn d(s: &mut u64) -> Digest { core::array::from_fn(|_| m(s)) }

    /// Edge indices (0, 1, all twenty low bits set, one bit set at each level, bits above the twenty levels,
    /// u64::MAX) and generated ones; both variants of `recipient`; generated digests, openings and selectors.
    #[test]
    fn pv_aspis_r3d_public_digest_lanes_matches_pin_body() {
        let mut s = 0x7233_6400_0000_0001u64;
        let mut indices = alloc::vec![0u64, 1, 2, 3, (1 << 20) - 1, (1 << 20) - 2, 1 << 20, (1 << 20) + 5, u64::MAX, u64::MAX - 1, 1 << 63];
        for level in 0..20 { indices.push(1 << level); indices.push((1 << level) - 1); indices.push(!(1u64 << level)); }
        for _ in 0..400 { let v = next(&mut s) ^ (next(&mut s) << 32); indices.push(v); indices.push(v & ((1 << 20) - 1)); }
        let (mut some, mut none) = (0usize, 0usize);
        for (case, index) in indices.into_iter().enumerate() {
            let transition = PoolV1PairLatePublicStatementV1 {
                live_snapshot: PoolV1PairLiveSnapshotV1 {
                    pool: [3; 32],
                    deployment_domain: [4; 32],
                    sequence: index,
                    next_pair_index: index,
                    current_root: d(&mut s),
                    frontier: core::array::from_fn(|_| d(&mut s)),
                },
                candidate_afterstate: PoolV1PairVerifiedAfterstateV1 {
                    next_pair_index: index.wrapping_add(1),
                    next_root: d(&mut s),
                    next_frontier: core::array::from_fn(|_| d(&mut s)),
                },
            };
            let recipient = if case % 2 == 0 { some += 1; Some(d(&mut s)) } else { none += 1; None };
            let public = SemanticPublic {
                variant: if recipient.is_some() { CompiledVariant::PrivateTransfer } else { CompiledVariant::Withdrawal },
                pool: [3; 32],
                deployment_domain: [4; 32],
                anchor: d(&mut s),
                nullifier: d(&mut s),
                asset_id: m(&mut s),
                recipient,
                change: d(&mut s),
                withdrawal_amount: if recipient.is_some() { None } else { Some(7) },
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                anchor_sequence: 42,
                destination: None,
                transition: &transition,
            };
            let openings = StateOnlyPoseidonOpenings {
                z: core::array::from_fn(|_| q(&mut s)),
                succ_z: core::array::from_fn(|_| q(&mut s)),
                xor12_z: core::array::from_fn(|_| q(&mut s)),
            };
            let point: [QM31; 10] = core::array::from_fn(|_| q(&mut s));
            let selectors = Selectors::boxed_at_point(&point);
            assert_eq!(
                public_digest_lanes(public, &openings, &selectors),
                public_digest_lanes_pin(public, &openings, &selectors),
                "case {case} index {index:#x}"
            );
        }
        assert!(some > 400 && none > 400);
    }
}

#[cfg(test)]
mod shared_prep_option_eq_tests {
    /// A-19: the `match` form of the append-index check equals the old `Option<u64>` comparison,
    /// including the overflow case (`checked_add` gives `None`).
    #[test]
    fn append_index_match_equals_option_comparison() {
        let edges = [0u64, 1, 2, 1 << 20, (1 << 20) - 1, u64::MAX - 1, u64::MAX];
        for &index in &edges {
            for &next in &edges {
                let old = index.checked_add(1) != Some(next);
                let new = match index.checked_add(1) {
                    Some(n) => n != next,
                    None => true,
                };
                assert_eq!(old, new, "{index} {next}");
            }
        }
    }
}

#[cfg(test)]
mod shared_prep_array_map_tests {
    use super::*;

    /// A-1: `empty_root` (array::from_fn) equals the old `[u32; 8]::map(M31)` for every level in the table.
    #[test]
    fn empty_root_from_fn_matches_map() {
        for level in 0..constants::POOL_V1_PAIR_EMPTY_ROOTS_V1.len() {
            assert_eq!(empty_root(level), constants::POOL_V1_PAIR_EMPTY_ROOTS_V1[level].map(M31), "{level}");
        }
    }
}
