//! Production-inactive row/masking inventory for the eight-lane pair forest.
//!
//! The existing pair profile uses blocks `0..=53` for Poseidon, blocks
//! `54..=59` for 21 private path directions, and block `60` for value and
//! occupancy auxiliaries.  A literal use of blocks `61..=63` for the three
//! new parents is raw-opening-rank deficient.  The forest therefore permutes
//! the same ten-block tail: blocks `54..=56` are the three historical
//! lane-to-super-root parents, blocks `57..=62` carry all 24 private
//! directions, and block `63` carries value and occupancy auxiliaries.  Each
//! direction uses a subset of the frozen three-opening geometry: current/bit
//! at `r` and ordered children at `successor(r)`. Boolean gating binds the
//! selected child to the current digest; the other child is the sibling
//! witness itself, avoiding a redundant sibling copy. Four paths occupy local
//! base rows `1,5,9,13` in every auxiliary block.
//!
//! This is a layout gate only.  It does not activate a profile, change the
//! prover, or claim that the resulting mask map has full rank.  The prover
//! rank gate consumes this exact inventory separately.

use alloc::vec::Vec;

use crate::trace_v4::TraceCell;

use super::{
    pair_tree_hiding::{
        build_pool_v1_pair_copy_row_schedule_v1, pool_v1_pair_aux_cell_is_relation_used_v1,
        PoolV1PairCopyRowLinkKindV1, PoolV1PairCopyRowLinkV1, PoolV1PairHidingLayoutErrorV1,
        POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1,
    },
    pair_tree_profile::{
        POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK, POOL_V1_PAIR_TRACE_BLOCK_ROWS,
        POOL_V1_PAIR_TRACE_COLUMNS, POOL_V1_PAIR_TRACE_ROWS,
    },
};

pub const POOL_V1_PAIR_FOREST_LANES_V1: usize = 8;
pub const POOL_V1_PAIR_FOREST_SUPER_ROOT_DEPTH_V1: usize = 3;
pub const POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1: usize = 24;
pub const POOL_V1_PAIR_FOREST_FIRST_SUPER_ROOT_BLOCK_V1: usize = 54;
pub const POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1: usize = 57;
pub const POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1: usize = 57 * 16;
pub const POOL_V1_PAIR_FOREST_PATH_AUX_ROW_END_V1: usize = 63 * 16;
pub const POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1: usize = 63 * 16;
pub const POOL_V1_PAIR_FOREST_INPUT_OCCUPANCY_AUX_ROW_V1: usize = 63 * 16 + 9;
pub const POOL_V1_PAIR_FOREST_OUTPUT_OCCUPANCY_AUX_ROW_V1: usize = 63 * 16 + 10;
pub const POOL_V1_PAIR_FOREST_SEMANTIC_ROW_END_V1: usize = 64 * 16;
pub const POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1: usize = 136;
pub const POOL_V1_PAIR_FOREST_COPY_ACTIVE_ROWS_V1: usize = 214;
pub const POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_CELLS_V1: usize = 3_773;
pub const PINNED_POOL_V1_PAIR_FOREST_COPY_ROW_SCHEDULE_FINGERPRINT_V1: u64 = 0x4808_09b8_3677_8dc6;
pub const PINNED_POOL_V1_PAIR_FOREST_COPY_ACTIVE_ROWS_FINGERPRINT_V1: u64 = 0xdf39_4a5a_8554_d09c;
pub const PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1: u64 = 0xe07edb1abe0dbb6e;

const POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1: [[usize; 4]; 6] = [
    [1, 5, 9, 13],
    [1, 5, 9, 13],
    [1, 5, 9, 13],
    [1, 5, 9, 13],
    [1, 5, 9, 13],
    [1, 5, 9, 13],
];

#[inline]
pub const fn pool_v1_pair_forest_path_base_row_v1(level: usize) -> Option<usize> {
    if level >= POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 {
        return None;
    }
    Some(
        POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1
            + (level / POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK) * POOL_V1_PAIR_TRACE_BLOCK_ROWS
            + POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1
                [level / POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK]
                [level % POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK],
    )
}

#[inline]
pub const fn pool_v1_pair_forest_membership_hash_block_v1(level: usize) -> Option<usize> {
    if level >= POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 {
        None
    } else if level <= 20 {
        Some(4 + level)
    } else {
        Some(33 + level)
    }
}

#[inline]
fn link(
    kind: PoolV1PairCopyRowLinkKindV1,
    producer_row: usize,
    consumer_row: usize,
) -> PoolV1PairCopyRowLinkV1 {
    PoolV1PairCopyRowLinkV1 {
        kind,
        producer_row: producer_row as u16,
        consumer_row: consumer_row as u16,
    }
}

fn endpoint_counts(
    links: &[PoolV1PairCopyRowLinkV1],
) -> Result<([u8; 1024], [u8; 1024]), PoolV1PairHidingLayoutErrorV1> {
    let mut producers = [0u8; 1024];
    let mut consumers = [0u8; 1024];
    // pv-aspis-rw (extraction rewrite, behaviour unchanged): the pin iterated an
    // array of `(row, &mut counts)` pairs; the two endpoints are now handled one
    // after the other, producer first, with the same test, the same error and
    // the same increment (evidence/pv-aspis-rewrite-20261111/notes/01-endpoint_counts.md).
    for link in links {
        let row = usize::from(link.producer_row);
        if row >= POOL_V1_PAIR_TRACE_ROWS || producers[row] >= 2 {
            return Err(PoolV1PairHidingLayoutErrorV1::EndpointCapacity { row: row as u16 });
        }
        producers[row] += 1;
        let row = usize::from(link.consumer_row);
        if row >= POOL_V1_PAIR_TRACE_ROWS || consumers[row] >= 2 {
            return Err(PoolV1PairHidingLayoutErrorV1::EndpointCapacity { row: row as u16 });
        }
        consumers[row] += 1;
    }
    Ok((producers, consumers))
}

/// Pin body of `endpoint_counts` (c7593d23fdc), kept only for the
/// rewrite-equivalence test.
#[cfg(test)]
fn endpoint_counts_pin(
    links: &[PoolV1PairCopyRowLinkV1],
) -> Result<([u8; 1024], [u8; 1024]), PoolV1PairHidingLayoutErrorV1> {
    let mut producers = [0u8; 1024];
    let mut consumers = [0u8; 1024];
    for link in links {
        for (row, counts) in [
            (usize::from(link.producer_row), &mut producers),
            (usize::from(link.consumer_row), &mut consumers),
        ] {
            if row >= POOL_V1_PAIR_TRACE_ROWS || counts[row] >= 2 {
                return Err(PoolV1PairHidingLayoutErrorV1::EndpointCapacity { row: row as u16 });
            }
            counts[row] += 1;
        }
    }
    Ok((producers, consumers))
}

pub fn build_pool_v1_pair_forest_copy_row_schedule_v1(
) -> Result<Vec<PoolV1PairCopyRowLinkV1>, PoolV1PairHidingLayoutErrorV1> {
    // pv-aspis-r2s (extraction rewrite, behaviour unchanged): counted loops in
    // place of `.into_iter().filter(..).collect()` and of `for .. in &mut links`;
    // the three links of one level are built by `forest_private_path_links`, so
    // that the level loop has no early return: it stops at the first level that
    // fails and that error is returned after the loop
    // (evidence/pv-aspis-r2s-20261112/README.md).
    let legacy = build_pool_v1_pair_copy_row_schedule_v1()?;
    let mut links = links_without_private_paths(&legacy);
    // The existing schedule's auxiliary endpoints live in rows 864..975.
    // Move that complete seven-block region forward by three blocks while
    // leaving every existing Poseidon endpoint unchanged.
    let mut index = 0usize;
    while index < links.len() {
        if usize::from(links[index].producer_row) >= 54 * POOL_V1_PAIR_TRACE_BLOCK_ROWS {
            links[index].producer_row += 3 * POOL_V1_PAIR_TRACE_BLOCK_ROWS as u16;
        }
        if usize::from(links[index].consumer_row) >= 54 * POOL_V1_PAIR_TRACE_BLOCK_ROWS {
            links[index].consumer_row += 3 * POOL_V1_PAIR_TRACE_BLOCK_ROWS as u16;
        }
        index += 1;
    }
    match links.try_reserve_exact(3 * POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1) {
        Ok(()) => {}
        Err(_) => return Err(PoolV1PairHidingLayoutErrorV1::Shape),
    }
    let mut failure = None;
    let mut level = 0usize;
    while level < POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 && failure.is_none() {
        match forest_private_path_links(level) {
            Ok(path_links) => {
                links.push(path_links[0]);
                links.push(path_links[1]);
                links.push(path_links[2]);
            }
            Err(error) => failure = Some(error),
        }
        level += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    if links.len() != POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 {
        return Err(PoolV1PairHidingLayoutErrorV1::Shape);
    }
    endpoint_counts(&links)?;
    Ok(links)
}

/// pv-aspis-r2s: the links of `scheduled`, in order, whose kind is not one of
/// the three private-path kinds (the former `filter(..).collect()`).
fn links_without_private_paths(
    scheduled: &[PoolV1PairCopyRowLinkV1],
) -> Vec<PoolV1PairCopyRowLinkV1> {
    let mut links = Vec::new();
    let mut index = 0usize;
    while index < scheduled.len() {
        let link = scheduled[index];
        if !matches!(
            link.kind,
            PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. }
                | PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. }
                | PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. }
        ) {
            links.push(link);
        }
        index += 1;
    }
    links
}

/// pv-aspis-r2s: the three links of one private-path level, in the order the
/// schedule lists them (current, left, right), or the first error of the three
/// row lookups, in the order auxiliary row, target block, previous block (the
/// former body of the level loop, with each `.ok_or(e)?` as a match).
fn forest_private_path_links(
    level: usize,
) -> Result<[PoolV1PairCopyRowLinkV1; 3], PoolV1PairHidingLayoutErrorV1> {
    let auxiliary = match pool_v1_pair_forest_path_base_row_v1(level) {
        Some(row) => row,
        None => return Err(PoolV1PairHidingLayoutErrorV1::Shape),
    };
    let target_block = match pool_v1_pair_forest_membership_hash_block_v1(level) {
        Some(block) => block,
        None => return Err(PoolV1PairHidingLayoutErrorV1::Shape),
    };
    let previous_block = if level == 0 {
        3
    } else {
        match pool_v1_pair_forest_membership_hash_block_v1(level - 1) {
            Some(block) => block,
            None => return Err(PoolV1PairHidingLayoutErrorV1::Shape),
        }
    };
    Ok([
        link(
            PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { level: level as u8 },
            previous_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS + 11,
            auxiliary,
        ),
        link(
            PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { level: level as u8 },
            auxiliary + 1,
            target_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS + 12,
        ),
        link(
            PoolV1PairCopyRowLinkKindV1::PrivatePathRight { level: level as u8 },
            auxiliary + 1,
            target_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS,
        ),
    ])
}

pub fn pool_v1_pair_forest_copy_active_rows_v1() -> Result<Vec<u16>, PoolV1PairHidingLayoutErrorV1>
{
    // pv-aspis-r2s: counted loop in place of `.into_iter().flat_map(..).collect()`;
    // producer row then consumer row of every link, in schedule order.
    let schedule = build_pool_v1_pair_forest_copy_row_schedule_v1()?;
    let mut rows = Vec::new();
    let mut index = 0usize;
    while index < schedule.len() {
        rows.push(schedule[index].producer_row);
        rows.push(schedule[index].consumer_row);
        index += 1;
    }
    rows.sort_unstable();
    rows.dedup();
    Ok(rows)
}

pub fn pool_v1_pair_forest_copy_active_row_masks_v1(
) -> Result<[u16; 64], PoolV1PairHidingLayoutErrorV1> {
    let mut masks = [0u16; 64];
    for row in pool_v1_pair_forest_copy_active_rows_v1()? {
        // pv-aspis-r3d: the shift amount is a u32 from the u16 row (no narrowing cast).
        masks[usize::from(row) >> 4u32] |= 1 << (u32::from(row) & 15);
    }
    Ok(masks)
}

pub fn pool_v1_pair_forest_copy_inactive_row_masks_v1(
) -> Result<[u16; 64], PoolV1PairHidingLayoutErrorV1> {
    Ok(pool_v1_pair_forest_copy_active_row_masks_v1()?.map(|mask| !mask))
}

fn forest_path_aux_cell_is_used(row: usize, column: usize) -> bool {
    for level in 0..POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 {
        let Some(base) = pool_v1_pair_forest_path_base_row_v1(level) else {
            return false;
        };
        if (row == base && column <= 8) || row == base + 1 {
            return true;
        }
    }
    false
}

#[inline]
fn forest_poseidon_row(row: usize) -> bool {
    row < POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 * POOL_V1_PAIR_TRACE_BLOCK_ROWS
}

fn forest_aux_cell_is_used(row: usize, column: usize) -> bool {
    if super::fee_conservation::is_partial_bit_cell(POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1, row, column) {
        return true;
    }
    if row < POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 {
        return false;
    }
    if row < POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 {
        forest_path_aux_cell_is_used(row, column)
    } else {
        let translated = row - 3 * POOL_V1_PAIR_TRACE_BLOCK_ROWS;
        pool_v1_pair_aux_cell_is_relation_used_v1(translated, column)
    }
}

/// pv-aspis-r2s: whether the cell is free of the relation: a padding row of
/// a Poseidon block (`padding`), or an auxiliary cell that the relation does
/// not use (`auxiliary`). The former two Boolean locals of the loop below:
/// `padding = poseidon && row % BLOCK_ROWS >= START`,
/// `auxiliary = !poseidon && !forest_aux_cell_is_used(row, column)`, tested as
/// `padding || auxiliary`; exactly one of the two can hold, by `poseidon`.
pub fn pool_v1_pair_forest_relation_free_mask_cell_v1(row: usize, column: usize) -> bool {
    if row >= POOL_V1_PAIR_TRACE_ROWS || column >= POOL_V1_PAIR_TRACE_COLUMNS {
        return false;
    }
    if forest_poseidon_row(row) {
        row % POOL_V1_PAIR_TRACE_BLOCK_ROWS
            >= POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1
    } else {
        !forest_aux_cell_is_used(row, column)
    }
}

pub fn pool_v1_pair_forest_relation_free_mask_cells_v1(
) -> Result<Vec<TraceCell>, PoolV1PairHidingLayoutErrorV1> {
    let _ = build_pool_v1_pair_forest_copy_row_schedule_v1()?;
    let mut cells = Vec::new();
    for column in 0..POOL_V1_PAIR_TRACE_COLUMNS {
        for row in 0..POOL_V1_PAIR_TRACE_ROWS {
            // pv-aspis-r2s: the test `padding || auxiliary` is the function
            // `pool_v1_pair_forest_relation_free_mask_cell_v1` (same calls, same order).
            if pool_v1_pair_forest_relation_free_mask_cell_v1(row, column) {
                cells.push(TraceCell {
                    row: row as u16,
                    column: column as u8,
                });
            }
        }
    }
    Ok(cells)
}

fn fingerprint_bytes<'a>(bytes: impl IntoIterator<Item = &'a u8>) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

fn copy_kind_code(kind: PoolV1PairCopyRowLinkKindV1) -> [u8; 3] {
    match kind {
        PoolV1PairCopyRowLinkKindV1::SpongeCarry { from, to } => [0, from, to],
        PoolV1PairCopyRowLinkKindV1::OwnerOutput => [1, 0, 0],
        PoolV1PairCopyRowLinkKindV1::NullifierKey => [2, 0, 0],
        PoolV1PairCopyRowLinkKindV1::InputSaltHead => [3, 0, 0],
        PoolV1PairCopyRowLinkKindV1::InputSaltTail => [4, 0, 0],
        PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { level } => [5, level, 0],
        PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { level } => [6, level, 0],
        PoolV1PairCopyRowLinkKindV1::PrivatePathRight { level } => [7, level, 0],
        PoolV1PairCopyRowLinkKindV1::ValueSource { value } => [8, value, 0],
        PoolV1PairCopyRowLinkKindV1::ConservationInput => [9, 0, 0],
        PoolV1PairCopyRowLinkKindV1::ConservationRecipient => [10, 0, 0],
        PoolV1PairCopyRowLinkKindV1::ConservationChange => [11, 0, 0],
        PoolV1PairCopyRowLinkKindV1::ConservationPartial => [12, 0, 0],
        PoolV1PairCopyRowLinkKindV1::InputSecondCommitment => [13, 0, 0],
        PoolV1PairCopyRowLinkKindV1::InputSelectedSide => [14, 0, 0],
        PoolV1PairCopyRowLinkKindV1::OutputSecondCommitment => [15, 0, 0],
        PoolV1PairCopyRowLinkKindV1::OutputPairFirst => [16, 0, 0],
        PoolV1PairCopyRowLinkKindV1::OutputPairFirstWithdrawal => [17, 0, 0],
        PoolV1PairCopyRowLinkKindV1::OutputPairSecond => [18, 0, 0],
        PoolV1PairCopyRowLinkKindV1::AppendCurrentLeft { level } => [19, level, 0],
        PoolV1PairCopyRowLinkKindV1::AppendCurrentRight { level } => [20, level, 0],
    }
}

pub fn pool_v1_pair_forest_copy_row_schedule_fingerprint_v1(
) -> Result<u64, PoolV1PairHidingLayoutErrorV1> {
    let bytes = build_pool_v1_pair_forest_copy_row_schedule_v1()?
        .into_iter()
        .flat_map(|link| {
            let kind = copy_kind_code(link.kind);
            let producer = link.producer_row.to_le_bytes();
            let consumer = link.consumer_row.to_le_bytes();
            [
                kind[0],
                kind[1],
                kind[2],
                producer[0],
                producer[1],
                consumer[0],
                consumer[1],
            ]
        })
        .collect::<Vec<_>>();
    Ok(fingerprint_bytes(bytes.iter()))
}

pub fn pool_v1_pair_forest_copy_active_rows_fingerprint_v1(
) -> Result<u64, PoolV1PairHidingLayoutErrorV1> {
    let bytes = pool_v1_pair_forest_copy_active_rows_v1()?
        .into_iter()
        .flat_map(u16::to_le_bytes)
        .collect::<Vec<_>>();
    Ok(fingerprint_bytes(bytes.iter()))
}

pub fn pool_v1_pair_forest_relation_free_mask_fingerprint_v1(
) -> Result<u64, PoolV1PairHidingLayoutErrorV1> {
    let bytes = pool_v1_pair_forest_relation_free_mask_cells_v1()?
        .into_iter()
        .flat_map(|cell| {
            let row = cell.row.to_le_bytes();
            [row[0], row[1], cell.column]
        })
        .collect::<Vec<_>>();
    Ok(fingerprint_bytes(bytes.iter()))
}

const _: () = assert!(POOL_V1_PAIR_FOREST_LANES_V1 == 1 << 3);
const _: () = assert!(POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 == 6 * 4);
const _: () = assert!(POOL_V1_PAIR_FOREST_FIRST_SUPER_ROOT_BLOCK_V1 * 16 == 864);
const _: () = assert!(POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 == 54 + 3);
const _: () = assert!(POOL_V1_PAIR_FOREST_SEMANTIC_ROW_END_V1 == POOL_V1_PAIR_TRACE_ROWS);

#[cfg(test)]
mod tests {
    use super::*;
    use std::println;

    fn contains(cells: &[TraceCell], row: usize, column: usize) -> bool {
        cells
            .binary_search_by_key(&(column as u8, row as u16), |cell| (cell.column, cell.row))
            .is_ok()
    }

    /// pv-aspis-rw: the rewritten `endpoint_counts` against the pin body, on the
    /// real schedule, on its prefixes, and on generated link lists that reach
    /// both error branches (a third use of a row; a row outside the trace) for
    /// the producer and for the consumer endpoint.
    #[test]
    fn pv_aspis_rw_endpoint_counts_matches_pin_body() {
        let schedule = build_pool_v1_pair_forest_copy_row_schedule_v1().unwrap();
        assert_eq!(endpoint_counts(&schedule), endpoint_counts_pin(&schedule));
        for end in 0..=schedule.len() {
            assert_eq!(endpoint_counts(&schedule[..end]), endpoint_counts_pin(&schedule[..end]));
        }
        let kind = schedule[0].kind;
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let (mut ok, mut capacity, mut range) = (0usize, 0usize, 0usize);
        for case in 0..20_000usize {
            let length = (next() % 48) as usize;
            // Small row ranges make a third use likely; every eighth case may
            // also name a row at or beyond the trace height.
            let span = [4u64, 16, 64, 1024, 1030, 65536][case % 6];
            let links: alloc::vec::Vec<_> = (0..length)
                .map(|_| PoolV1PairCopyRowLinkV1 {
                    kind,
                    producer_row: (next() % span) as u16,
                    consumer_row: (next() % span) as u16,
                })
                .collect();
            let new = endpoint_counts(&links);
            assert_eq!(new, endpoint_counts_pin(&links));
            match new {
                Ok(_) => ok += 1,
                Err(PoolV1PairHidingLayoutErrorV1::EndpointCapacity { row })
                    if usize::from(row) >= POOL_V1_PAIR_TRACE_ROWS =>
                {
                    range += 1
                }
                Err(_) => capacity += 1,
            }
        }
        assert!(ok > 100 && capacity > 100 && range > 100, "{ok} {capacity} {range}");
    }

    #[test]
    fn every_private_path_uses_distinct_frozen_z_and_successor_rows() {
        let mut occupied = [false; POOL_V1_PAIR_TRACE_ROWS];
        for level in 0..POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 {
            let base = pool_v1_pair_forest_path_base_row_v1(level).unwrap();
            for row in [base, base + 1] {
                assert_eq!(base >> 4, row >> 4);
                assert!(!occupied[row], "path row collision at {row}");
                occupied[row] = true;
            }
        }
    }

    #[test]
    fn exact_forest_layout_inventory() {
        let schedule = build_pool_v1_pair_forest_copy_row_schedule_v1().unwrap();
        let active = pool_v1_pair_forest_copy_active_rows_v1().unwrap();
        let masks = pool_v1_pair_forest_relation_free_mask_cells_v1().unwrap();
        assert_eq!(schedule.len(), 136);
        assert_eq!(active.len(), POOL_V1_PAIR_FOREST_COPY_ACTIVE_ROWS_V1);
        assert_eq!(masks.len(), POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_CELLS_V1);
        for bit in 0..30 {
            let (row, column) = super::super::fee_conservation::partial_bit_cell(1008, bit);
            assert!(!contains(&masks, row, column));
        }
        assert_eq!(pool_v1_pair_forest_path_base_row_v1(21), Some(997));
        assert_eq!(pool_v1_pair_forest_path_base_row_v1(22), Some(1001));
        assert_eq!(pool_v1_pair_forest_path_base_row_v1(23), Some(1005));
        assert_eq!(pool_v1_pair_forest_membership_hash_block_v1(21), Some(54));
        assert_eq!(pool_v1_pair_forest_membership_hash_block_v1(22), Some(55));
        assert_eq!(pool_v1_pair_forest_membership_hash_block_v1(23), Some(56));
        assert!(!contains(&masks, 864, 0));
        assert!(!contains(&masks, 876, 0));
        assert!(contains(&masks, 877, 0));
        assert!(!contains(&masks, 997, 0));
        assert_eq!(
            pool_v1_pair_forest_copy_row_schedule_fingerprint_v1().unwrap(),
            PINNED_POOL_V1_PAIR_FOREST_COPY_ROW_SCHEDULE_FINGERPRINT_V1
        );
        assert_eq!(
            pool_v1_pair_forest_copy_active_rows_fingerprint_v1().unwrap(),
            PINNED_POOL_V1_PAIR_FOREST_COPY_ACTIVE_ROWS_FINGERPRINT_V1
        );
        assert_eq!(
            pool_v1_pair_forest_relation_free_mask_fingerprint_v1().unwrap(),
            PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        );
        println!(
            "forest links={} active={} masks={} copy_fp={:#018x} active_fp={:#018x} mask_fp={:#018x}",
            schedule.len(),
            active.len(),
            masks.len(),
            pool_v1_pair_forest_copy_row_schedule_fingerprint_v1().unwrap(),
            pool_v1_pair_forest_copy_active_rows_fingerprint_v1().unwrap(),
            pool_v1_pair_forest_relation_free_mask_fingerprint_v1().unwrap(),
        );
    }
}

/// Bodies at 6eccfb5dfa2 of the functions rewritten by pv-aspis-r2s, kept only
/// for the differential tests below.
#[cfg(test)]
mod pv_aspis_r2s_tests {
    use super::*;

    // Verbatim schedule body at 4e8dec876c7, with only its function name changed.
    use super::super::pair_tree_hiding::POOL_V1_PAIR_COPY_ROW_LINKS_V1;
    use super::super::pair_tree_profile::{
        pool_v1_pair_path_base_row_v1, POOL_V1_PAIR_PRIVATE_DIRECTIONS,
        POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW, POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW,
    };

fn build_pool_v1_pair_copy_row_schedule_v1_pin(
) -> Result<Vec<PoolV1PairCopyRowLinkV1>, PoolV1PairHidingLayoutErrorV1> {
    let mut links = Vec::with_capacity(POOL_V1_PAIR_COPY_ROW_LINKS_V1);

    for (from, to) in [
        (1usize, 2usize),
        (2, 3),
        (25, 26),
        (27, 28),
        (28, 29),
        (30, 31),
        (31, 32),
    ] {
        links.push(link(
            PoolV1PairCopyRowLinkKindV1::SpongeCarry {
                from: from as u8,
                to: to as u8,
            },
            from * 16 + 11,
            to * 16,
        ));
    }

    links.push(link(PoolV1PairCopyRowLinkKindV1::OwnerOutput, 11, 28));
    links.push(link(PoolV1PairCopyRowLinkKindV1::NullifierKey, 12, 412));
    links.push(link(PoolV1PairCopyRowLinkKindV1::InputSaltHead, 44, 428));
    links.push(link(PoolV1PairCopyRowLinkKindV1::InputSaltTail, 60, 428));

    for level in 0..POOL_V1_PAIR_PRIVATE_DIRECTIONS {
        let aux =
            pool_v1_pair_path_base_row_v1(level).ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?;
        let previous_output = (3 + level) * 16 + 11;
        let target_block = 4 + level;
        links.push(link(
            PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { level: level as u8 },
            previous_output,
            aux,
        ));
        links.push(link(
            PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { level: level as u8 },
            aux + 1,
            target_block * 16 + 12,
        ));
        links.push(link(
            PoolV1PairCopyRowLinkKindV1::PrivatePathRight { level: level as u8 },
            aux + 1,
            target_block * 16,
        ));
    }

    for (value, source_row, destination_row) in
        [(0u8, 44usize, 960usize), (1, 460, 962), (2, 508, 964)]
    {
        links.push(link(
            PoolV1PairCopyRowLinkKindV1::ValueSource { value },
            source_row,
            destination_row,
        ));
    }
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::ConservationInput,
        960,
        966,
    ));
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::ConservationRecipient,
        962,
        966,
    ));
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::ConservationChange,
        964,
        967,
    ));
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::ConservationPartial,
        966,
        967,
    ));

    // Historical input-pair occupancy: duplicate the committed right child
    // and private selected-side bit into one row-local certificate.
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::InputSecondCommitment,
        64,
        POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW,
    ));
    let input_selected_side_row =
        pool_v1_pair_path_base_row_v1(0).ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?;
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::InputSelectedSide,
        input_selected_side_row,
        POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW,
    ));

    // Newly appended output pair: the change commitment is certified in its
    // own occupancy row before that same complete digest enters the right
    // child of block 33. The recipient is the always-occupied left child.
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::OutputSecondCommitment,
        32 * 16 + 11,
        POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW,
    ));
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::OutputPairFirst,
        29 * 16 + 11,
        33 * 16 + 12,
    ));
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::OutputPairFirstWithdrawal,
        32 * 16 + 11,
        33 * 16 + 12,
    ));
    links.push(link(
        PoolV1PairCopyRowLinkKindV1::OutputPairSecond,
        POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW,
        33 * 16,
    ));

    for level in 0..20usize {
        let previous_output = (33 + level) * 16 + 11;
        let target_block = 34 + level;
        links.push(link(
            PoolV1PairCopyRowLinkKindV1::AppendCurrentLeft { level: level as u8 },
            previous_output,
            target_block * 16 + 12,
        ));
        links.push(link(
            PoolV1PairCopyRowLinkKindV1::AppendCurrentRight { level: level as u8 },
            previous_output,
            target_block * 16,
        ));
    }

    if links.len() != POOL_V1_PAIR_COPY_ROW_LINKS_V1 {
        return Err(PoolV1PairHidingLayoutErrorV1::Shape);
    }
    endpoint_counts(&links)?;
    Ok(links)
}

    fn build_schedule_pin() -> Result<Vec<PoolV1PairCopyRowLinkV1>, PoolV1PairHidingLayoutErrorV1> {
        let mut links = build_pool_v1_pair_copy_row_schedule_v1_pin()?
            .into_iter()
            .filter(|scheduled| {
                !matches!(
                    scheduled.kind,
                    PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. }
                        | PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. }
                        | PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. }
                )
            })
            .collect::<Vec<_>>();
        for scheduled in &mut links {
            if usize::from(scheduled.producer_row) >= 54 * POOL_V1_PAIR_TRACE_BLOCK_ROWS {
                scheduled.producer_row += 3 * POOL_V1_PAIR_TRACE_BLOCK_ROWS as u16;
            }
            if usize::from(scheduled.consumer_row) >= 54 * POOL_V1_PAIR_TRACE_BLOCK_ROWS {
                scheduled.consumer_row += 3 * POOL_V1_PAIR_TRACE_BLOCK_ROWS as u16;
            }
        }
        links.reserve(3 * POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1);
        for level in 0..POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 {
            let auxiliary = pool_v1_pair_forest_path_base_row_v1(level)
                .ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?;
            let target_block = pool_v1_pair_forest_membership_hash_block_v1(level)
                .ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?;
            let previous_block = if level == 0 {
                3
            } else {
                pool_v1_pair_forest_membership_hash_block_v1(level - 1)
                    .ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?
            };
            links.push(link(
                PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { level: level as u8 },
                previous_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS + 11,
                auxiliary,
            ));
            links.push(link(
                PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { level: level as u8 },
                auxiliary + 1,
                target_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS + 12,
            ));
            links.push(link(
                PoolV1PairCopyRowLinkKindV1::PrivatePathRight { level: level as u8 },
                auxiliary + 1,
                target_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS,
            ));
        }
        if links.len() != POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 {
            return Err(PoolV1PairHidingLayoutErrorV1::Shape);
        }
        endpoint_counts(&links)?;
        Ok(links)
    }

    fn active_rows_pin() -> Result<Vec<u16>, PoolV1PairHidingLayoutErrorV1> {
        let mut rows = build_schedule_pin()?
            .into_iter()
            .flat_map(|link| [link.producer_row, link.consumer_row])
            .collect::<Vec<_>>();
        rows.sort_unstable();
        rows.dedup();
        Ok(rows)
    }

    fn active_row_masks_pin() -> Result<[u16; 64], PoolV1PairHidingLayoutErrorV1> {
        let mut masks = [0u16; 64];
        for row in active_rows_pin()? {
            masks[usize::from(row) >> 4] |= 1 << (usize::from(row) & 15);
        }
        Ok(masks)
    }

    fn relation_free_mask_cells_pin() -> Result<Vec<TraceCell>, PoolV1PairHidingLayoutErrorV1> {
        let _ = build_schedule_pin()?;
        let mut cells = Vec::new();
        for column in 0..POOL_V1_PAIR_TRACE_COLUMNS {
            for row in 0..POOL_V1_PAIR_TRACE_ROWS {
                let poseidon = forest_poseidon_row(row);
                let padding = poseidon
                    && row % POOL_V1_PAIR_TRACE_BLOCK_ROWS
                        >= POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1;
                let auxiliary = !poseidon && !forest_aux_cell_is_used(row, column);
                if padding || auxiliary {
                    cells.push(TraceCell {
                        row: row as u16,
                        column: column as u8,
                    });
                }
            }
        }
        Ok(cells)
    }

    /// These functions take no input: the comparison is on their one output,
    /// and for the per-cell and per-level helpers on every argument in and a
    /// little beyond the range the callers use.
    #[test]
    fn pv_aspis_r2s_forest_hiding_rewrites_match_old_bodies() {
        assert_eq!(build_pool_v1_pair_forest_copy_row_schedule_v1(), build_schedule_pin());
        assert!(build_schedule_pin().is_ok());
        assert_eq!(pool_v1_pair_forest_copy_active_rows_v1(), active_rows_pin());
        assert_eq!(pool_v1_pair_forest_copy_active_row_masks_v1(), active_row_masks_pin());
        assert_eq!(
            pool_v1_pair_forest_relation_free_mask_cells_v1(),
            relation_free_mask_cells_pin()
        );
        for column in 0..POOL_V1_PAIR_TRACE_COLUMNS + 2 {
            for row in 0..POOL_V1_PAIR_TRACE_ROWS + 64 {
                let poseidon = forest_poseidon_row(row);
                let padding = poseidon
                    && row % POOL_V1_PAIR_TRACE_BLOCK_ROWS
                        >= POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1;
                let auxiliary = !poseidon && !forest_aux_cell_is_used(row, column);
                // The public predicate restricts the old internal formula to
                // trace coordinates; its valid-domain inventory is unchanged.
                let in_trace = row < POOL_V1_PAIR_TRACE_ROWS
                    && column < POOL_V1_PAIR_TRACE_COLUMNS;
                assert_eq!(pool_v1_pair_forest_relation_free_mask_cell_v1(row, column),
                    in_trace && (padding || auxiliary));
            }
        }
        // Levels beyond the private directions: the old loop body's first
        // `ok_or` fails there, and so does the helper, with the same error.
        for level in 0..POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 + 8 {
            let old = (|| {
                let auxiliary = pool_v1_pair_forest_path_base_row_v1(level)
                    .ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?;
                let target_block = pool_v1_pair_forest_membership_hash_block_v1(level)
                    .ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?;
                let previous_block = if level == 0 {
                    3
                } else {
                    pool_v1_pair_forest_membership_hash_block_v1(level - 1)
                        .ok_or(PoolV1PairHidingLayoutErrorV1::Shape)?
                };
                Ok::<_, PoolV1PairHidingLayoutErrorV1>([
                    link(
                        PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { level: level as u8 },
                        previous_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS + 11,
                        auxiliary,
                    ),
                    link(
                        PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { level: level as u8 },
                        auxiliary + 1,
                        target_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS + 12,
                    ),
                    link(
                        PoolV1PairCopyRowLinkKindV1::PrivatePathRight { level: level as u8 },
                        auxiliary + 1,
                        target_block * POOL_V1_PAIR_TRACE_BLOCK_ROWS,
                    ),
                ])
            })();
            assert_eq!(forest_private_path_links(level), old, "level {level}");
        }
        // The retained links are the old `filter` on arbitrary link lists.
        let schedule = build_pool_v1_pair_copy_row_schedule_v1().unwrap();
        for end in 0..=schedule.len() {
            let old: Vec<_> = schedule[..end]
                .iter()
                .copied()
                .filter(|scheduled| {
                    !matches!(
                        scheduled.kind,
                        PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. }
                            | PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. }
                            | PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. }
                    )
                })
                .collect();
            assert_eq!(links_without_private_paths(&schedule[..end]), old);
        }
    }
}
