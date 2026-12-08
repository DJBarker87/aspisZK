//! Production-inactive eight-lane forest trace compiler.
//!
//! This preserves the legacy pair compiler and relocates only its auxiliary
//! tail. Three private witness directions and siblings extend the historical
//! input path to the global forest root. The live append remains the existing
//! depth-20 selected output-lane transition in blocks `34..=53`.

use alloc::{vec, vec::Vec};

use aspis_core::field::{M31, QM31};

use crate::{
    logup::{
        build_copy_logup_helper, compress_tagged_tuple, verify_copy_logup_constraints, CopyLogUpRow,
    },
    poseidon2::{evaluate_trace_round_pair, Digest, MERKLE_NODE_COMPRESSION_V3_TWEAK, RATE},
    state_only_trace::StateOnlyTraceFoundation,
    trace_v4::TraceCell,
};

use super::{
    incremental_merkle::IncrementalMerkleTreeV1,
    pair_forest_copy_builder::{merge_banks, CopyBanks, CopyRecords},
    pair_forest_hiding::{
        build_pool_v1_pair_forest_copy_row_schedule_v1, POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1,
        POOL_V1_PAIR_FOREST_INPUT_OCCUPANCY_AUX_ROW_V1,
        POOL_V1_PAIR_FOREST_OUTPUT_OCCUPANCY_AUX_ROW_V1, POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,
        POOL_V1_PAIR_FOREST_SUPER_ROOT_DEPTH_V1, POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1,
    },
    pair_terminal::PoolV1PairVerifiedAfterstateV1,
    pair_trace::{
        build_pool_v1_pair_copy_registry_v1, pair_empty_roots, validate_common, value_bits,
        PoolV1PairCopyLinkV1, PoolV1PairCopyTupleV1, PoolV1PairCopyWeightV1,
        PoolV1PairInputNoteWitnessV1, PoolV1PairTraceBankV1,
        PoolV1PairTraceCellV1, PoolV1PairTraceErrorV1, PoolV1PairTracePublicOutputsV1,
        PoolV1PairTraceVariantV1, PoolV1PairTupleLimbV1, POOL_V1_PAIR_COPY_TAG_BASE_V1,
        POOL_V1_PAIR_VALUE_BITS, POOL_V1_PAIR_VALUE_COUNT,
    },
    pair_tree_hiding::PoolV1PairCopyRowLinkKindV1,
    pair_tree_profile::{
        PoolV1PairLatePublicStatementV1, PoolV1PairLeafWitnessV1, PoolV1PairLiveSnapshotV1,
        POOL_V1_PAIR_TRACE_COLUMNS, POOL_V1_PAIR_TRACE_ROWS,
    },
    payment_relation::{
        validate_pool_v1_private_transfer_public_v1, validate_pool_v1_withdrawal_public_v1,
        PoolV1OutputNoteWitnessV1, PoolV1PaymentRelationContextV1, PoolV1PaymentRuntimeBindingV1,
        PoolV1PrivateTransferPublicV1, PoolV1WithdrawalPublicV1,
    },
    pool_v1_nullifier, pool_v1_tree_parent,
};
use crate::VALUE_LIMIT;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestInputNoteWitnessV1 {
    pub pair: PoolV1PairInputNoteWitnessV1,
    pub super_root_siblings: [Digest; POOL_V1_PAIR_FOREST_SUPER_ROOT_DEPTH_V1],
    /// Private input-lane path bits. They are intentionally independent of the
    /// operationally selected output lane.
    pub super_root_directions: [bool; POOL_V1_PAIR_FOREST_SUPER_ROOT_DEPTH_V1],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestPrivateTransferWitnessV1 {
    pub input: PoolV1PairForestInputNoteWitnessV1,
    pub recipient: PoolV1OutputNoteWitnessV1,
    pub change: PoolV1OutputNoteWitnessV1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestWithdrawalWitnessV1 {
    pub input: PoolV1PairForestInputNoteWitnessV1,
    pub change: PoolV1OutputNoteWitnessV1,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestTraceV1 {
    pub stable: StateOnlyTraceFoundation,
    pub late: [Vec<M31>; POOL_V1_PAIR_TRACE_COLUMNS],
    pub variant: PoolV1PairTraceVariantV1,
    pub private_directions: [M31; POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1],
    pub value_bits: [[M31; POOL_V1_PAIR_VALUE_BITS]; POOL_V1_PAIR_VALUE_COUNT],
    pub public_outputs: PoolV1PairTracePublicOutputsV1,
    pub afterstate: super::pair_terminal::PoolV1PairVerifiedAfterstateV1,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestMergedC1CompilationV1 {
    pub trace: PoolV1PairForestTraceV1,
    pub semantic_c1: StateOnlyTraceFoundation,
    pub public_statement: PoolV1PairLatePublicStatementV1,
}

#[cfg(not(test))]
fn lane_root(input: &PoolV1PairInputNoteWitnessV1) -> Result<Digest, PoolV1PairTraceErrorV1> {
    let mut current = input
        .pair_leaf
        .leaf_digest()
        .map_err(PoolV1PairTraceErrorV1::PairLeaf)?;
    for level in 0u32..20 {
        let sibling = input.membership.siblings[level as usize];
        current = if ((input.membership.index >> level) & 1) == 0 {
            pool_v1_tree_parent(&current, &sibling)
        } else {
            pool_v1_tree_parent(&sibling, &current)
        };
    }
    Ok(current)
}

#[cfg(test)]
fn lane_root_cemit2(input: &PoolV1PairInputNoteWitnessV1) -> Result<Digest, PoolV1PairTraceErrorV1> {
    let mut current = input
        .pair_leaf
        .leaf_digest()
        .map_err(PoolV1PairTraceErrorV1::PairLeaf)?;
    for level in 0u32..20 {
        let sibling = input.membership.siblings[level as usize];
        current = if ((input.membership.index >> level) & 1) == 0 {
            pool_v1_tree_parent(&current, &sibling)
        } else {
            pool_v1_tree_parent(&sibling, &current)
        };
    }
    Ok(current)
}

#[cfg(test)]
fn lane_root(input: &PoolV1PairInputNoteWitnessV1) -> Result<Digest, PoolV1PairTraceErrorV1> {
    let expected = lane_root_pinned(input);
    let actual = lane_root_cemit2(input);
    assert_eq!(actual, expected);
    actual
}

fn temporary_context<'a>(
    context: PoolV1PaymentRelationContextV1<'a>,
    anchor_root: Digest,
) -> PoolV1PaymentRelationContextV1<'a> {
    PoolV1PaymentRelationContextV1 {
        runtime_binding: PoolV1PaymentRuntimeBindingV1 {
            anchor_root,
            ..context.runtime_binding
        },
        spent_nullifiers: context.spent_nullifiers,
    }
}

/// The pre-migration compiler (legacy writers and relocation), retained only
/// as native differential evidence for the migration (LOG D68.2).
#[cfg(feature = "pool-v1-pair-forest-writer-reference")]
#[path = "pair_forest_trace_reference.rs"]
pub mod reference;
// The retained reference text names `super::pair_trace` (its original path).
#[cfg(feature = "pool-v1-pair-forest-writer-reference")]
use super::pair_trace;

/// Merge the stable and late banks (rows 544..864 from the late bank). The
/// shape check and the copy are the extracted `merge_check` / `merge_copy`
/// (LOG D68.2); a failed shape check is `Shape`, as before.
pub fn merge_pool_v1_pair_forest_trace_banks_v1(
    trace: &PoolV1PairForestTraceV1,
) -> Result<StateOnlyTraceFoundation, PoolV1PairTraceErrorV1> {
    if trace.stable.c1.len() != POOL_V1_PAIR_TRACE_COLUMNS
        || trace
            .stable
            .c1
            .iter()
            .any(|column| column.len() != POOL_V1_PAIR_TRACE_ROWS)
        || trace
            .late
            .iter()
            .any(|column| column.len() != POOL_V1_PAIR_TRACE_ROWS)
    {
        return Err(PoolV1PairTraceErrorV1::Shape);
    }
    let c1 = merge_banks(&trace.stable.c1, &trace.late).ok_or(PoolV1PairTraceErrorV1::Shape)?;
    Ok(StateOnlyTraceFoundation { c1 })
}

/// Replay every one of the 57 forest permutation blocks from its committed
/// row-0/row-12 inputs with the production round equations, independently of
/// the extracted writers that filled them (the forest counterpart of the
/// legacy compiler's physical-row replay).
fn validate_forest_poseidon_row(
    columns: &[Vec<M31>; 16],
    block: usize,
    local_row: usize,
    expected: [M31; 16],
) -> Result<(), PoolV1PairTraceErrorV1> {
    for lane in 0..16 {
        if columns[lane][block * 16 + local_row] != expected[lane] {
            return Err(PoolV1PairTraceErrorV1::BlockMismatch {
                block: block as u8,
                local_row: local_row as u8,
                lane: lane as u8,
            });
        }
    }
    Ok(())
}

fn validate_forest_poseidon_block(
    columns: &[Vec<M31>; 16],
    block: usize,
) -> Result<(), PoolV1PairTraceErrorV1> {
    let base = block * 16;
    let mut state = core::array::from_fn(|lane| columns[lane][base]);
    for lane in 0..RATE {
        state[lane] = state[lane].add(columns[lane][base + 12]);
    }
    let mut result = Ok(());
    let mut local_row = 0;
    while local_row < 11 && result.is_ok() {
        match evaluate_trace_round_pair(state, local_row) {
            Some((_, second)) => {
                result = validate_forest_poseidon_row(columns, block, local_row + 1, second);
                state = second;
            }
            None => result = Err(PoolV1PairTraceErrorV1::HashSchedule),
        }
        local_row += 1;
    }
    local_row = 13;
    while local_row < 16 && result.is_ok() {
        result = validate_forest_poseidon_row(columns, block, local_row, [M31::ZERO; 16]);
        local_row += 1;
    }
    result
}

fn validate_forest_poseidon_rows(banks: &CopyBanks) -> Result<(), PoolV1PairTraceErrorV1> {
    let mut result = Ok(());
    let mut block = 0;
    while block < 57 && result.is_ok() {
        let columns = if 34 <= block && block < 54 {
            &banks.late
        } else {
            &banks.stable
        };
        result = validate_forest_poseidon_block(columns, block);
        block += 1;
    }
    result
}

/// The checked live append (blocks 34..53): the afterstate comes from the
/// incremental tree, and the copy-built append root must equal its root.
fn late_append(
    records: &CopyRecords,
    snapshot: PoolV1PairLiveSnapshotV1,
    output_pair: Digest,
) -> Result<PoolV1PairVerifiedAfterstateV1, PoolV1PairTraceErrorV1> {
    if snapshot.sequence != snapshot.next_pair_index {
        return Err(PoolV1PairTraceErrorV1::SnapshotBindingMismatch);
    }
    let empty = pair_empty_roots();
    let source = IncrementalMerkleTreeV1::from_parts_with_empty_roots(
        snapshot.next_pair_index,
        snapshot.current_root,
        snapshot.frontier,
        &empty,
    )
    .map_err(PoolV1PairTraceErrorV1::Tree)?;
    let (next, _) = source
        .append_one_with_empty_roots(output_pair, &empty)
        .map_err(PoolV1PairTraceErrorV1::Tree)?;
    if records.append_root() != next.root {
        return Err(PoolV1PairTraceErrorV1::SnapshotBindingMismatch);
    }
    Ok(PoolV1PairVerifiedAfterstateV1 {
        next_pair_index: next.next_leaf_index,
        next_root: next.root,
        next_frontier: next.frontier,
    })
}

/// The public values a forest compilation is checked against.
#[cfg_attr(test, derive(Clone, Copy))]
struct ForestPublic {
    anchor: Digest,
    nullifier: Digest,
    recipient_commitment: Option<Digest>,
    change_commitment: Digest,
    asset: M31,
}

/// Build the forest compilation from the extracted copies (LOG D68.2), after
/// the caller's statement, binding and conservation checks.  The digest checks
/// run in the pre-migration order: input commitment, pair leaf, lane anchor,
/// nullifier, recipient, change, output pair, live append, super-root
/// canonicity, global anchor.  `recipient` is `Some` exactly for a transfer.
#[cfg(not(test))]
fn compile_forest_from_copies(
    input: &PoolV1PairForestInputNoteWitnessV1,
    out_value: u32,
    recipient: Option<&PoolV1OutputNoteWitnessV1>,
    change: &PoolV1OutputNoteWitnessV1,
    public: ForestPublic,
    lane_anchor: Digest,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    let pair = &input.pair;
    let records = CopyRecords::new(input, out_value, recipient, change, &snapshot, public.asset);
    if pair.pair_leaf.selected_commitment(pair.selected_second) != &records.input_leaf() {
        return Err(PoolV1PairTraceErrorV1::SelectedCommitmentMismatch);
    }
    if records.path_digest(1)
        != pair
            .pair_leaf
            .leaf_digest()
            .map_err(PoolV1PairTraceErrorV1::PairLeaf)?
    {
        return Err(PoolV1PairTraceErrorV1::SelectedCommitmentMismatch);
    }
    if records.path_digest(21) != lane_anchor {
        return Err(PoolV1PairTraceErrorV1::AnchorMismatch);
    }
    let nullifier = records.nullifier();
    if nullifier != public.nullifier
        || nullifier != pool_v1_nullifier(&pair.nullifier_key, &pair.salt)
    {
        return Err(PoolV1PairTraceErrorV1::NullifierMismatch);
    }
    let change_commitment = records.change();
    let recipient_commitment = match public.recipient_commitment {
        Some(expected) => {
            let recipient_commitment = records.recipient();
            if recipient_commitment != expected {
                return Err(PoolV1PairTraceErrorV1::RecipientCommitmentMismatch);
            }
            Some(recipient_commitment)
        }
        None => None,
    };
    if change_commitment != public.change_commitment {
        return Err(PoolV1PairTraceErrorV1::ChangeCommitmentMismatch);
    }
    match recipient_commitment {
        Some(recipient_commitment) => {
            PoolV1PairLeafWitnessV1::two_outputs(recipient_commitment, change_commitment)
        }
        None => PoolV1PairLeafWitnessV1::single_output(change_commitment),
    }
    .map_err(PoolV1PairTraceErrorV1::PairLeaf)?;
    let output_pair = records.output_pair();
    let afterstate = late_append(&records, snapshot, output_pair)?;
    let mut noncanonical = false;
    let mut node = 0;
    while node < input.super_root_siblings.len() && !noncanonical {
        let mut limb = 0;
        while limb < input.super_root_siblings[node].len() && !noncanonical {
            noncanonical = input.super_root_siblings[node][limb].0 >= aspis_core::field::P;
            limb += 1;
        }
        node += 1;
    }
    if noncanonical {
        return Err(PoolV1PairTraceErrorV1::WitnessDigest);
    }
    let anchor = records.path_digest(24);
    if anchor != public.anchor {
        return Err(PoolV1PairTraceErrorV1::AnchorMismatch);
    }
    let banks = match records.banks() { Some(banks) => banks, None => return Err(PoolV1PairTraceErrorV1::Shape) };
    validate_forest_poseidon_rows(&banks)?;
    let mut private_directions = [M31::ZERO; POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1];
    let mut level = 0u32;
    while (level as usize) < POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 {
        private_directions[level as usize] = M31(if level == 0 {
            u32::from(pair.selected_second)
        } else if level <= 20 {
            (pair.membership.index >> (level - 1)) & 1
        } else {
            u32::from(input.super_root_directions[(level - 21) as usize])
        });
        level += 1;
    }
    let (variant, public_outputs) = match recipient_commitment {
        Some(recipient_commitment) => (
            PoolV1PairTraceVariantV1::PrivateTransfer,
            PoolV1PairTracePublicOutputsV1::PrivateTransfer {
                anchor,
                nullifier,
                recipient_commitment,
                change_commitment,
                output_pair,
            },
        ),
        None => (
            PoolV1PairTraceVariantV1::Withdrawal,
            PoolV1PairTracePublicOutputsV1::Withdrawal {
                anchor,
                nullifier,
                change_commitment,
                output_pair,
            },
        ),
    };
    let CopyBanks {
        mut stable,
        late,
        mut merged,
    } = banks;
    super::fee_conservation::write_partial_bits(&mut stable, POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1);
    super::fee_conservation::write_partial_bits(&mut merged, POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1);
    Ok(PoolV1PairForestMergedC1CompilationV1 {
        public_statement: PoolV1PairLatePublicStatementV1 {
            live_snapshot: snapshot,
            candidate_afterstate: afterstate,
        },
        trace: PoolV1PairForestTraceV1 {
            stable: StateOnlyTraceFoundation { c1: stable },
            late,
            variant,
            private_directions,
            value_bits: [
                value_bits(pair.value),
                value_bits(out_value),
                value_bits(change.value),
            ],
            public_outputs,
            afterstate,
        },
        semantic_c1: StateOnlyTraceFoundation { c1: merged },
    })
}

#[cfg(test)]
fn compile_forest_from_copies_cemit2(
    input: &PoolV1PairForestInputNoteWitnessV1,
    out_value: u32,
    recipient: Option<&PoolV1OutputNoteWitnessV1>,
    change: &PoolV1OutputNoteWitnessV1,
    public: ForestPublic,
    lane_anchor: Digest,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    let pair = &input.pair;
    let records = CopyRecords::new(input, out_value, recipient, change, &snapshot, public.asset);
    if pair.pair_leaf.selected_commitment(pair.selected_second) != &records.input_leaf() {
        return Err(PoolV1PairTraceErrorV1::SelectedCommitmentMismatch);
    }
    if records.path_digest(1)
        != pair
            .pair_leaf
            .leaf_digest()
            .map_err(PoolV1PairTraceErrorV1::PairLeaf)?
    {
        return Err(PoolV1PairTraceErrorV1::SelectedCommitmentMismatch);
    }
    if records.path_digest(21) != lane_anchor {
        return Err(PoolV1PairTraceErrorV1::AnchorMismatch);
    }
    let nullifier = records.nullifier();
    if nullifier != public.nullifier
        || nullifier != pool_v1_nullifier(&pair.nullifier_key, &pair.salt)
    {
        return Err(PoolV1PairTraceErrorV1::NullifierMismatch);
    }
    let change_commitment = records.change();
    let recipient_commitment = match public.recipient_commitment {
        Some(expected) => {
            let recipient_commitment = records.recipient();
            if recipient_commitment != expected {
                return Err(PoolV1PairTraceErrorV1::RecipientCommitmentMismatch);
            }
            Some(recipient_commitment)
        }
        None => None,
    };
    if change_commitment != public.change_commitment {
        return Err(PoolV1PairTraceErrorV1::ChangeCommitmentMismatch);
    }
    match recipient_commitment {
        Some(recipient_commitment) => {
            PoolV1PairLeafWitnessV1::two_outputs(recipient_commitment, change_commitment)
        }
        None => PoolV1PairLeafWitnessV1::single_output(change_commitment),
    }
    .map_err(PoolV1PairTraceErrorV1::PairLeaf)?;
    let output_pair = records.output_pair();
    let afterstate = late_append(&records, snapshot, output_pair)?;
    let mut noncanonical = false;
    let mut node = 0;
    while node < input.super_root_siblings.len() && !noncanonical {
        let mut limb = 0;
        while limb < input.super_root_siblings[node].len() && !noncanonical {
            noncanonical = input.super_root_siblings[node][limb].0 >= aspis_core::field::P;
            limb += 1;
        }
        node += 1;
    }
    if noncanonical {
        return Err(PoolV1PairTraceErrorV1::WitnessDigest);
    }
    let anchor = records.path_digest(24);
    if anchor != public.anchor {
        return Err(PoolV1PairTraceErrorV1::AnchorMismatch);
    }
    let banks = match records.banks() { Some(banks) => banks, None => return Err(PoolV1PairTraceErrorV1::Shape) };
    validate_forest_poseidon_rows(&banks)?;
    let mut private_directions = [M31::ZERO; POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1];
    let mut level = 0u32;
    while (level as usize) < POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 {
        private_directions[level as usize] = M31(if level == 0 {
            u32::from(pair.selected_second)
        } else if level <= 20 {
            (pair.membership.index >> (level - 1)) & 1
        } else {
            u32::from(input.super_root_directions[(level - 21) as usize])
        });
        level += 1;
    }
    let (variant, public_outputs) = match recipient_commitment {
        Some(recipient_commitment) => (
            PoolV1PairTraceVariantV1::PrivateTransfer,
            PoolV1PairTracePublicOutputsV1::PrivateTransfer {
                anchor,
                nullifier,
                recipient_commitment,
                change_commitment,
                output_pair,
            },
        ),
        None => (
            PoolV1PairTraceVariantV1::Withdrawal,
            PoolV1PairTracePublicOutputsV1::Withdrawal {
                anchor,
                nullifier,
                change_commitment,
                output_pair,
            },
        ),
    };
    let CopyBanks {
        mut stable,
        late,
        mut merged,
    } = banks;
    super::fee_conservation::write_partial_bits(&mut stable, POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1);
    super::fee_conservation::write_partial_bits(&mut merged, POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1);
    Ok(PoolV1PairForestMergedC1CompilationV1 {
        public_statement: PoolV1PairLatePublicStatementV1 {
            live_snapshot: snapshot,
            candidate_afterstate: afterstate,
        },
        trace: PoolV1PairForestTraceV1 {
            stable: StateOnlyTraceFoundation { c1: stable },
            late,
            variant,
            private_directions,
            value_bits: [
                value_bits(pair.value),
                value_bits(out_value),
                value_bits(change.value),
            ],
            public_outputs,
            afterstate,
        },
        semantic_c1: StateOnlyTraceFoundation { c1: merged },
    })
}

#[cfg(test)]
fn compile_forest_from_copies(
    input: &PoolV1PairForestInputNoteWitnessV1,
    out_value: u32,
    recipient: Option<&PoolV1OutputNoteWitnessV1>,
    change: &PoolV1OutputNoteWitnessV1,
    public: ForestPublic,
    lane_anchor: Digest,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    let expected = compile_forest_from_copies_pinned(input, out_value, recipient, change, public, lane_anchor, snapshot);
    let actual = compile_forest_from_copies_cemit2(input, out_value, recipient, change, public, lane_anchor, snapshot);
    assert_eq!(actual, expected);
    actual
}

// Scan precisely the raw field limbs used by CopyRecords, before hashing or trace work.
fn forest_digest_canonical(digest: &Digest) -> bool {
    let mut valid = true;
    let mut limb = 0;
    while limb < digest.len() {
        valid = valid && digest[limb].0 < aspis_core::field::P;
        limb += 1;
    }
    valid
}

fn forest_witness_canonical(
    input: &PoolV1PairForestInputNoteWitnessV1,
    recipient: Option<&PoolV1OutputNoteWitnessV1>,
    change: &PoolV1OutputNoteWitnessV1,
    snapshot: &PoolV1PairLiveSnapshotV1,
    asset: M31,
) -> Result<(), PoolV1PairTraceErrorV1> {
    let pair = &input.pair;
    let mut valid = forest_digest_canonical(&pair.nullifier_key)
        && forest_digest_canonical(&pair.salt)
        && forest_digest_canonical(&pair.pair_leaf.first_commitment)
        && forest_digest_canonical(&pair.pair_leaf.second_commitment)
        && pair.pair_leaf.second_occupied.0 < aspis_core::field::P
        && pair.pair_leaf.second_occupancy_inverse.0 < aspis_core::field::P
        && forest_digest_canonical(&change.owner_key)
        && forest_digest_canonical(&change.salt)
        && forest_digest_canonical(&snapshot.current_root)
        && asset.0 < aspis_core::field::P;
    match recipient {
        Some(note) => {
            valid = valid && forest_digest_canonical(&note.owner_key)
                && forest_digest_canonical(&note.salt);
        }
        None => {}
    }
    let mut node = 0;
    while node < pair.membership.siblings.len() {
        valid = valid && forest_digest_canonical(&pair.membership.siblings[node]);
        node += 1;
    }
    node = 0;
    while node < input.super_root_siblings.len() {
        valid = valid && forest_digest_canonical(&input.super_root_siblings[node]);
        node += 1;
    }
    node = 0;
    while node < snapshot.frontier.len() {
        valid = valid && forest_digest_canonical(&snapshot.frontier[node]);
        node += 1;
    }
    if valid { Ok(()) } else { Err(PoolV1PairTraceErrorV1::WitnessDigest) }
}

pub fn compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(
    public: &PoolV1PrivateTransferPublicV1,
    witness: &PoolV1PairForestPrivateTransferWitnessV1,
    context: PoolV1PaymentRelationContextV1<'_>,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    forest_witness_canonical(&witness.input, Some(&witness.recipient), &witness.change, &snapshot, public.asset_id)?;
    let lane_anchor = lane_root(&witness.input.pair)?;
    let temporary_public = PoolV1PrivateTransferPublicV1 {
        anchor_root: lane_anchor,
        ..*public
    };
    validate_pool_v1_private_transfer_public_v1(&temporary_public)
        .map_err(PoolV1PairTraceErrorV1::Statement)?;
    validate_common(
        temporary_public.pool,
        temporary_public.deployment_domain,
        temporary_public.anchor_sequence,
        temporary_public.anchor_root,
        temporary_public.nullifier,
        temporary_public.asset_id,
        &witness.input.pair,
        temporary_context(context, lane_anchor),
    )?;
    if snapshot.pool != public.pool || snapshot.deployment_domain != public.deployment_domain {
        return Err(PoolV1PairTraceErrorV1::SnapshotBindingMismatch);
    }
    let fee_sum = match witness.recipient.value.checked_add(witness.change.value) {
        Some(sum) => sum.checked_add(public.fee_amount),
        None => None,
    };
    if witness.recipient.value == 0
        || witness.recipient.value >= VALUE_LIMIT
        || witness.change.value >= VALUE_LIMIT
        || match fee_sum {
            Some(total) => total != witness.input.pair.value,
            None => true,
        }
    {
        return Err(PoolV1PairTraceErrorV1::Conservation);
    }
    compile_forest_from_copies(
        &witness.input,
        witness.recipient.value,
        Some(&witness.recipient),
        &witness.change,
        ForestPublic {
            anchor: public.anchor_root,
            nullifier: public.nullifier,
            recipient_commitment: Some(public.recipient_commitment),
            change_commitment: public.change_commitment,
            asset: public.asset_id,
        },
        lane_anchor,
        snapshot,
    )
}

pub fn compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(
    public: &PoolV1WithdrawalPublicV1,
    witness: &PoolV1PairForestWithdrawalWitnessV1,
    context: PoolV1PaymentRelationContextV1<'_>,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    forest_witness_canonical(&witness.input, None, &witness.change, &snapshot, public.asset_id)?;
    let lane_anchor = lane_root(&witness.input.pair)?;
    let temporary_public = PoolV1WithdrawalPublicV1 {
        anchor_root: lane_anchor,
        ..*public
    };
    validate_pool_v1_withdrawal_public_v1(&temporary_public)
        .map_err(PoolV1PairTraceErrorV1::Statement)?;
    validate_common(
        temporary_public.pool,
        temporary_public.deployment_domain,
        temporary_public.anchor_sequence,
        temporary_public.anchor_root,
        temporary_public.nullifier,
        temporary_public.asset_id,
        &witness.input.pair,
        temporary_context(context, lane_anchor),
    )?;
    if snapshot.pool != public.pool || snapshot.deployment_domain != public.deployment_domain {
        return Err(PoolV1PairTraceErrorV1::SnapshotBindingMismatch);
    }
    let fee_sum = match public.amount.checked_add(witness.change.value) {
        Some(sum) => sum.checked_add(public.fee_amount),
        None => None,
    };
    if witness.change.value >= VALUE_LIMIT
        || match fee_sum {
            Some(total) => total != witness.input.pair.value,
            None => true,
        }
    {
        return Err(PoolV1PairTraceErrorV1::Conservation);
    }
    compile_forest_from_copies(
        &witness.input,
        public.amount,
        None,
        &witness.change,
        ForestPublic {
            anchor: public.anchor_root,
            nullifier: public.nullifier,
            recipient_commitment: None,
            change_commitment: public.change_commitment,
            asset: public.asset_id,
        },
        lane_anchor,
        snapshot,
    )
}

fn tuple_cells(row: usize, start: usize, count: usize, tweak_right: bool) -> PoolV1PairCopyTupleV1 {
    // pv-aspis-r3d: `(544..864).contains(&row)` as the two comparisons it stands for.
    let bank = if 544 <= row && row < 864 {
        PoolV1PairTraceBankV1::Late
    } else {
        PoolV1PairTraceBankV1::Stable
    };
    let mut limbs = [PoolV1PairTupleLimbV1::Zero; 16];
    for lane in 0..count {
        let column = start + lane;
        let offset = if tweak_right && lane + 1 == count {
            M31::ZERO.sub(MERKLE_NODE_COMPRESSION_V3_TWEAK)
        } else {
            M31::ZERO
        };
        limbs[lane] = PoolV1PairTupleLimbV1::Cell {
            source: PoolV1PairTraceCellV1 {
                bank,
                cell: TraceCell {
                    row: row as u16,
                    column: column as u8,
                },
            },
            offset,
        };
    }
    PoolV1PairCopyTupleV1 {
        row: row as u16,
        limbs,
    }
}

fn translate_aux_tuple(mut tuple: PoolV1PairCopyTupleV1) -> PoolV1PairCopyTupleV1 {
    if usize::from(tuple.row) >= 864 {
        tuple.row += 48;
    }
    for limb in &mut tuple.limbs {
        if let PoolV1PairTupleLimbV1::Cell { source, .. } = limb {
            if usize::from(source.cell.row) >= 864 {
                source.cell.row += 48;
            }
        }
    }
    tuple
}

fn path_kind(kind: PoolV1PairCopyRowLinkKindV1) -> bool {
    matches!(
        kind,
        PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. }
            | PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. }
            | PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. }
    )
}

/// pv-aspis-rw: index of the first link of `legacy` (lowest index) whose kind
/// equals `kind`, or `None`: `legacy.iter().position(|link| link.kind == kind)`
/// as a counted loop.
fn first_link_of_kind(
    legacy: &[PoolV1PairCopyLinkV1],
    kind: PoolV1PairCopyRowLinkKindV1,
) -> Option<usize> {
    let mut index = 0;
    while index < legacy.len() {
        if legacy[index].kind == kind {
            return Some(index);
        }
        index += 1;
    }
    None
}

pub fn build_pool_v1_pair_forest_copy_registry_v1(
) -> Result<Vec<PoolV1PairCopyLinkV1>, PoolV1PairTraceErrorV1> {
    let legacy = build_pool_v1_pair_copy_registry_v1()?;
    let schedule = build_pool_v1_pair_forest_copy_row_schedule_v1()
        .map_err(|_| PoolV1PairTraceErrorV1::CopyLayout)?;
    // pv-aspis-r2s (extraction rewrite, behaviour unchanged): a counted loop
    // over the schedule in place of `for scheduled in schedule`; the body of
    // one iteration is `forest_copy_link`, so that the loop has no early
    // return: it stops at the first link that fails and that error is returned
    // after the loop (evidence/pv-aspis-r2s-20261112/README.md).
    let mut output = Vec::with_capacity(schedule.len());
    let mut failure = None;
    let mut index = 0usize;
    while index < schedule.len() && failure.is_none() {
        match forest_copy_link(&legacy, schedule[index], output.len() as u16) {
            Ok(copy_link) => output.push(copy_link),
            Err(error) => failure = Some(error),
        }
        index += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    if output.len() != POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 {
        return Err(PoolV1PairTraceErrorV1::CopyLayout);
    }
    Ok(output)
}

/// pv-aspis-r2s: the registry link of one scheduled row link, with identifier
/// `id` (the number of links already built), or `CopyLayout` (the former body
/// of the loop of `build_pool_v1_pair_forest_copy_registry_v1`; `.ok_or(e)?`
/// as a match).
fn forest_copy_link(
    legacy: &[PoolV1PairCopyLinkV1],
    scheduled: super::pair_tree_hiding::PoolV1PairCopyRowLinkV1,
    id: u16,
) -> Result<PoolV1PairCopyLinkV1, PoolV1PairTraceErrorV1> {
    let (producer, consumer, weight) = if path_kind(scheduled.kind) {
        match scheduled.kind {
            PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. } => (
                tuple_cells(usize::from(scheduled.producer_row), 0, 8, false),
                tuple_cells(usize::from(scheduled.consumer_row), 1, 8, false),
                PoolV1PairCopyWeightV1::One,
            ),
            PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. } => (
                tuple_cells(usize::from(scheduled.producer_row), 0, 8, false),
                tuple_cells(usize::from(scheduled.consumer_row), 0, 8, false),
                PoolV1PairCopyWeightV1::One,
            ),
            PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. } => (
                tuple_cells(usize::from(scheduled.producer_row), 8, 8, false),
                tuple_cells(usize::from(scheduled.consumer_row), 8, 8, true),
                PoolV1PairCopyWeightV1::One,
            ),
            _ => return Err(PoolV1PairTraceErrorV1::CopyLayout),
        }
    } else {
        let old_index = match first_link_of_kind(legacy, scheduled.kind) {
            Some(found) => found,
            None => return Err(PoolV1PairTraceErrorV1::CopyLayout),
        };
        let old = &legacy[old_index];
        (
            translate_aux_tuple(old.producer),
            translate_aux_tuple(old.consumer),
            old.weight,
        )
    };
    if producer.row != scheduled.producer_row || consumer.row != scheduled.consumer_row {
        return Err(PoolV1PairTraceErrorV1::CopyLayout);
    }
    Ok(PoolV1PairCopyLinkV1 {
        id,
        tag: M31(POOL_V1_PAIR_COPY_TAG_BASE_V1 + u32::from(id)),
        kind: scheduled.kind,
        weight,
        producer,
        consumer,
    })
}

/// Pin body of `build_pool_v1_pair_forest_copy_registry_v1` (c7593d23fdc), kept
/// only for the rewrite-equivalence test; the two builders it calls are
/// parameters so that the test can vary them.
#[cfg(test)]
fn build_pool_v1_pair_forest_copy_registry_v1_pin_with(
    legacy: Vec<PoolV1PairCopyLinkV1>,
    schedule: Vec<super::pair_tree_hiding::PoolV1PairCopyRowLinkV1>,
) -> Result<Vec<PoolV1PairCopyLinkV1>, PoolV1PairTraceErrorV1> {
    let mut output = Vec::with_capacity(schedule.len());
    for scheduled in schedule {
        let (producer, consumer, weight) = if path_kind(scheduled.kind) {
            match scheduled.kind {
                PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. } => (
                    tuple_cells(usize::from(scheduled.producer_row), 0, 8, false),
                    tuple_cells(usize::from(scheduled.consumer_row), 1, 8, false),
                    PoolV1PairCopyWeightV1::One,
                ),
                PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. } => (
                    tuple_cells(usize::from(scheduled.producer_row), 0, 8, false),
                    tuple_cells(usize::from(scheduled.consumer_row), 0, 8, false),
                    PoolV1PairCopyWeightV1::One,
                ),
                PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. } => (
                    tuple_cells(usize::from(scheduled.producer_row), 8, 8, false),
                    tuple_cells(usize::from(scheduled.consumer_row), 8, 8, true),
                    PoolV1PairCopyWeightV1::One,
                ),
                _ => return Err(PoolV1PairTraceErrorV1::CopyLayout),
            }
        } else {
            let old = legacy
                .iter()
                .find(|link| link.kind == scheduled.kind)
                .ok_or(PoolV1PairTraceErrorV1::CopyLayout)?;
            (
                translate_aux_tuple(old.producer),
                translate_aux_tuple(old.consumer),
                old.weight,
            )
        };
        if producer.row != scheduled.producer_row || consumer.row != scheduled.consumer_row {
            return Err(PoolV1PairTraceErrorV1::CopyLayout);
        }
        let id = output.len() as u16;
        output.push(PoolV1PairCopyLinkV1 {
            id,
            tag: M31(POOL_V1_PAIR_COPY_TAG_BASE_V1 + u32::from(id)),
            kind: scheduled.kind,
            weight,
            producer,
            consumer,
        });
    }
    if output.len() != POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 {
        return Err(PoolV1PairTraceErrorV1::CopyLayout);
    }
    Ok(output)
}

#[cfg(test)]
mod pv_aspis_rw_tests {
    use super::*;

    /// pv-aspis-rw: the rewritten registry builder returns what the pin body
    /// returns on the two real builders (the function has no input), and on
    /// damaged copies of them that reach every error exit of the body.
    #[test]
    fn pv_aspis_rw_copy_registry_matches_pin_body() {
        let legacy = build_pool_v1_pair_copy_registry_v1().unwrap();
        let schedule = build_pool_v1_pair_forest_copy_row_schedule_v1().unwrap();
        let new = build_pool_v1_pair_forest_copy_registry_v1();
        assert!(new.is_ok());
        assert_eq!(
            new,
            build_pool_v1_pair_forest_copy_registry_v1_pin_with(legacy.clone(), schedule.clone())
        );
        // The pin body's `find` and the counted loop agree on every kind of the
        // schedule, for the real legacy registry and for shortened, reversed and
        // duplicated copies of it (so absent kinds and repeated kinds occur).
        let mut variants = vec![legacy.clone(), Vec::new()];
        variants.push(legacy.iter().rev().copied().collect());
        variants.push(legacy.iter().chain(legacy.iter()).copied().collect());
        for cut in [1usize, 7, legacy.len() / 2, legacy.len() - 1] {
            variants.push(legacy[..cut].to_vec());
            variants.push(legacy[cut..].to_vec());
        }
        let (mut found, mut absent) = (0usize, 0usize);
        for variant in &variants {
            for scheduled in &schedule {
                let pin = variant.iter().position(|link| link.kind == scheduled.kind);
                assert_eq!(first_link_of_kind(variant, scheduled.kind), pin);
                assert_eq!(
                    pin.map(|index| &variant[index]),
                    variant.iter().find(|link| link.kind == scheduled.kind)
                );
                if pin.is_some() {
                    found += 1
                } else {
                    absent += 1
                }
            }
        }
        assert!(found > 500 && absent > 500, "{found} {absent}");
    }
}

fn tuple_value(trace: &PoolV1PairForestTraceV1, tuple: PoolV1PairCopyTupleV1) -> [M31; 16] {
    // pv-aspis-r3d: counted loop over the sixteen limbs in place of
    // `tuple.limbs.map(|limb| ..)`; the limbs are read in the same order and
    // each value is the same expression (`tuple_limb_value`, the former
    // closure body).
    let mut values = [M31::ZERO; 16];
    let mut index = 0usize;
    while index < 16 {
        values[index] = tuple_limb_value(trace, tuple.limbs[index]);
        index += 1;
    }
    values
}

/// pv-aspis-r3d: the value of one limb of a tuple (the closure body of the
/// former `tuple.limbs.map(..)` in `tuple_value`). The bank is matched with
/// the cell read in each arm, in place of a `match` whose value is a
/// reference to one of the two banks; the cell read is the same.
fn tuple_limb_value(trace: &PoolV1PairForestTraceV1, limb: PoolV1PairTupleLimbV1) -> M31 {
    match limb {
        PoolV1PairTupleLimbV1::Zero => M31::ZERO,
        PoolV1PairTupleLimbV1::Cell { source, offset } => match source.bank {
            PoolV1PairTraceBankV1::Stable => {
                trace.stable.c1[source.cell.column as usize][source.cell.row as usize].add(offset)
            }
            PoolV1PairTraceBankV1::Late => {
                trace.late[source.cell.column as usize][source.cell.row as usize].add(offset)
            }
        },
    }
}

fn copy_weight(
    weight: PoolV1PairCopyWeightV1,
    append_index: u64,
    variant: PoolV1PairTraceVariantV1,
) -> M31 {
    match weight {
        PoolV1PairCopyWeightV1::One => M31::ONE,
        PoolV1PairCopyWeightV1::PrivateTransferOnly => M31(u32::from(
            variant == PoolV1PairTraceVariantV1::PrivateTransfer,
        )),
        PoolV1PairCopyWeightV1::WithdrawalOnly => {
            M31(u32::from(variant == PoolV1PairTraceVariantV1::Withdrawal))
        }
        PoolV1PairCopyWeightV1::AppendCurrentLeft { level } => {
            M31(1 - ((append_index >> u32::from(level)) & 1) as u32)
        }
        PoolV1PairCopyWeightV1::AppendCurrentRight { level } => {
            M31(((append_index >> u32::from(level)) & 1) as u32)
        }
    }
}

pub fn pool_v1_pair_forest_copy_rows_v1(
    trace: &PoolV1PairForestTraceV1,
    append_index: u64,
    lambda: QM31,
) -> Result<Vec<CopyLogUpRow>, PoolV1PairTraceErrorV1> {
    let empty = CopyLogUpRow {
        producer_values: [QM31::ZERO; 2],
        producer_weights: [M31::ZERO; 2],
        consumer_values: [QM31::ZERO; 2],
        consumer_weights: [M31::ZERO; 2],
    };
    let mut rows = vec![empty; 1024];
    // pv-aspis-r2s (extraction rewrite, behaviour unchanged): a counted loop
    // over the registry in place of `for link in ..` with an inner loop over
    // the two endpoints; one link is `place_copy_link` (producer endpoint,
    // then consumer endpoint), so that the loop has no early return: it stops
    // at the first link that fails and that error is returned after the loop
    // (evidence/pv-aspis-r2s-20261112/README.md).
    let registry = build_pool_v1_pair_forest_copy_registry_v1()?;
    let mut failure = None;
    let mut index = 0usize;
    while index < registry.len() && failure.is_none() {
        let link = registry[index];
        let weight = copy_weight(link.weight, append_index, trace.variant);
        match place_copy_link(&mut rows, trace, &link, weight, lambda) {
            Ok(()) => {}
            Err(error) => failure = Some(error),
        }
        index += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(rows)
}

/// pv-aspis-r2s: both endpoints of one registry link, the producer first (the
/// former inner loop over `[(link.producer, true), (link.consumer, false)]`).
fn place_copy_link(
    rows: &mut [CopyLogUpRow],
    trace: &PoolV1PairForestTraceV1,
    link: &PoolV1PairCopyLinkV1,
    weight: M31,
    lambda: QM31,
) -> Result<(), PoolV1PairTraceErrorV1> {
    place_copy_endpoint(rows, trace, link.tag, link.producer, true, weight, lambda)?;
    place_copy_endpoint(rows, trace, link.tag, link.consumer, false, weight, lambda)
}

/// pv-aspis-r2s: one endpoint of a registry link (the former body of the inner
/// loop): the row of the tuple, on the producer or the consumer side; the first
/// slot of that side whose weight is zero, or `CopyLayout` when there is none;
/// the compressed tuple and the weight written to that slot.
fn place_copy_endpoint(
    rows: &mut [CopyLogUpRow],
    trace: &PoolV1PairForestTraceV1,
    tag: M31,
    tuple: PoolV1PairCopyTupleV1,
    producer: bool,
    weight: M31,
    lambda: QM31,
) -> Result<(), PoolV1PairTraceErrorV1> {
    let row = &mut rows[tuple.row as usize];
    if producer {
        let slot = match first_zero_weight(&row.producer_weights) {
            Some(found) => found,
            None => return Err(PoolV1PairTraceErrorV1::CopyLayout),
        };
        row.producer_values[slot] =
            compress_tagged_tuple(tag, &tuple_value(trace, tuple), lambda);
        row.producer_weights[slot] = weight;
    } else {
        let slot = match first_zero_weight(&row.consumer_weights) {
            Some(found) => found,
            None => return Err(PoolV1PairTraceErrorV1::CopyLayout),
        };
        row.consumer_values[slot] =
            compress_tagged_tuple(tag, &tuple_value(trace, tuple), lambda);
        row.consumer_weights[slot] = weight;
    }
    Ok(())
}

/// pv-aspis-r2s: the lowest slot whose weight is zero, or `None`:
/// `weights.iter().position(|value| *value == M31::ZERO)` for the two slots.
fn first_zero_weight(weights: &[M31; 2]) -> Option<usize> {
    if weights[0] == M31::ZERO {
        Some(0)
    } else if weights[1] == M31::ZERO {
        Some(1)
    } else {
        None
    }
}

/// Body of `pool_v1_pair_forest_copy_rows_v1` at 6eccfb5dfa2, kept only for
/// the differential test of the pv-aspis-r2s rewrite; the registry is a
/// parameter so that the test can vary it.
#[cfg(test)]
pub(crate) fn pool_v1_pair_forest_copy_rows_v1_pin_with(
    registry: Vec<PoolV1PairCopyLinkV1>,
    trace: &PoolV1PairForestTraceV1,
    append_index: u64,
    lambda: QM31,
) -> Result<Vec<CopyLogUpRow>, PoolV1PairTraceErrorV1> {
    let empty = CopyLogUpRow {
        producer_values: [QM31::ZERO; 2],
        producer_weights: [M31::ZERO; 2],
        consumer_values: [QM31::ZERO; 2],
        consumer_weights: [M31::ZERO; 2],
    };
    let mut rows = vec![empty; 1024];
    for link in registry {
        let weight = copy_weight(link.weight, append_index, trace.variant);
        for (tuple, producer) in [(link.producer, true), (link.consumer, false)] {
            let row = &mut rows[tuple.row as usize];
            let (values, weights) = if producer {
                (&mut row.producer_values, &mut row.producer_weights)
            } else {
                (&mut row.consumer_values, &mut row.consumer_weights)
            };
            let slot = weights
                .iter()
                .position(|value| *value == M31::ZERO)
                .ok_or(PoolV1PairTraceErrorV1::CopyLayout)?;
            values[slot] = compress_tagged_tuple(link.tag, &tuple_value_pin(trace, tuple), lambda);
            weights[slot] = weight;
        }
    }
    Ok(rows)
}

/// The rewritten loop of `pool_v1_pair_forest_copy_rows_v1` with the registry
/// as a parameter (test only; the same statements as the function above).
#[cfg(test)]
pub(crate) fn pool_v1_pair_forest_copy_rows_v1_new_with(
    registry: Vec<PoolV1PairCopyLinkV1>,
    trace: &PoolV1PairForestTraceV1,
    append_index: u64,
    lambda: QM31,
) -> Result<Vec<CopyLogUpRow>, PoolV1PairTraceErrorV1> {
    let empty = CopyLogUpRow {
        producer_values: [QM31::ZERO; 2],
        producer_weights: [M31::ZERO; 2],
        consumer_values: [QM31::ZERO; 2],
        consumer_weights: [M31::ZERO; 2],
    };
    let mut rows = vec![empty; 1024];
    let mut failure = None;
    let mut index = 0usize;
    while index < registry.len() && failure.is_none() {
        let link = registry[index];
        let weight = copy_weight(link.weight, append_index, trace.variant);
        match place_copy_link(&mut rows, trace, &link, weight, lambda) {
            Ok(()) => {}
            Err(error) => failure = Some(error),
        }
        index += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(rows)
}

pub fn verify_pool_v1_pair_forest_copy_registry_v1(
    trace: &PoolV1PairForestTraceV1,
    append_index: u64,
    lambda: QM31,
    chi: QM31,
) -> Result<(), PoolV1PairTraceErrorV1> {
    let rows = pool_v1_pair_forest_copy_rows_v1(trace, append_index, lambda)?;
    let helper =
        build_copy_logup_helper(&rows, chi).map_err(|_| PoolV1PairTraceErrorV1::CopyImbalance)?;
    verify_copy_logup_constraints(&rows, &helper, chi)
        .map_err(|_| PoolV1PairTraceErrorV1::CopyImbalance)
}

const _: () = assert!(POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 == 1008);
const _: () = assert!(POOL_V1_PAIR_FOREST_INPUT_OCCUPANCY_AUX_ROW_V1 == 1017);
const _: () = assert!(POOL_V1_PAIR_FOREST_OUTPUT_OCCUPANCY_AUX_ROW_V1 == 1018);

/// pv-aspis-r3d: differential test of `copy_weight` (shift amounts spelled `u32::from(level)`) against its body
/// at 4e8dec876c7 (lines 738-758 there), kept verbatim below as `copy_weight_pin`.
#[cfg(test)]
mod pv_aspis_r3d_copy_weight {
    use super::*;

    fn copy_weight_pin(
        weight: PoolV1PairCopyWeightV1,
        append_index: u64,
        variant: PoolV1PairTraceVariantV1,
    ) -> M31 {
        match weight {
            PoolV1PairCopyWeightV1::One => M31::ONE,
            PoolV1PairCopyWeightV1::PrivateTransferOnly => M31(u32::from(
                variant == PoolV1PairTraceVariantV1::PrivateTransfer,
            )),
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

    /// Every weight kind, both variants, every level 0..=63 (the registry uses 0..20; a level of 64 or more
    /// overflows the shift in both bodies and is not called), edge and generated append indices.
    #[test]
    fn pv_aspis_r3d_copy_weight_matches_pin_body() {
        let mut s = 0x7233_6400_0000_0002u64;
        let mut next = move || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); s >> 11 };
        let mut indices = alloc::vec![0u64, 1, 2, 13, 0x5555_5555, 0xaaaa_aaaa_aaaa_aaaa, (1 << 20) - 1, 1 << 20, u64::MAX, 1 << 63];
        for _ in 0..200 { indices.push(next() ^ (next() << 32)); }
        let mut compared = 0usize;
        for append_index in indices {
            for variant in [PoolV1PairTraceVariantV1::PrivateTransfer, PoolV1PairTraceVariantV1::Withdrawal] {
                let mut weights = alloc::vec![
                    PoolV1PairCopyWeightV1::One,
                    PoolV1PairCopyWeightV1::PrivateTransferOnly,
                    PoolV1PairCopyWeightV1::WithdrawalOnly,
                ];
                for level in 0..64u8 {
                    weights.push(PoolV1PairCopyWeightV1::AppendCurrentLeft { level });
                    weights.push(PoolV1PairCopyWeightV1::AppendCurrentRight { level });
                }
                for weight in weights {
                    assert_eq!(
                        copy_weight(weight, append_index, variant),
                        copy_weight_pin(weight, append_index, variant),
                        "{weight:?} {append_index:#x} {variant:?}"
                    );
                    compared += 1;
                }
            }
        }
        assert!(compared > 50_000);
    }
}

/// pv-aspis-r3d: the bodies of `tuple_cells` and `tuple_value` at 4e8dec876c7
/// (`(544..864).contains(&row)`, `tuple.limbs.map(..)`), kept verbatim only for
/// the differential tests. Neither calls a function that the rewrite changed.
#[cfg(test)]
fn tuple_cells_pin(row: usize, start: usize, count: usize, tweak_right: bool) -> PoolV1PairCopyTupleV1 {
    let bank = if (544..864).contains(&row) {
        PoolV1PairTraceBankV1::Late
    } else {
        PoolV1PairTraceBankV1::Stable
    };
    let mut limbs = [PoolV1PairTupleLimbV1::Zero; 16];
    for lane in 0..count {
        let column = start + lane;
        let offset = if tweak_right && lane + 1 == count {
            M31::ZERO.sub(MERKLE_NODE_COMPRESSION_V3_TWEAK)
        } else {
            M31::ZERO
        };
        limbs[lane] = PoolV1PairTupleLimbV1::Cell {
            source: PoolV1PairTraceCellV1 {
                bank,
                cell: TraceCell {
                    row: row as u16,
                    column: column as u8,
                },
            },
            offset,
        };
    }
    PoolV1PairCopyTupleV1 {
        row: row as u16,
        limbs,
    }
}

#[cfg(test)]
fn tuple_value_pin(trace: &PoolV1PairForestTraceV1, tuple: PoolV1PairCopyTupleV1) -> [M31; 16] {
    tuple.limbs.map(|limb| match limb {
        PoolV1PairTupleLimbV1::Zero => M31::ZERO,
        PoolV1PairTupleLimbV1::Cell { source, offset } => {
            let columns = match source.bank {
                PoolV1PairTraceBankV1::Stable => &trace.stable.c1,
                PoolV1PairTraceBankV1::Late => &trace.late,
            };
            columns[source.cell.column as usize][source.cell.row as usize].add(offset)
        }
    })
}

/// pv-aspis-r3d: `tuple_value` and, separately, its kept body, for the test in
/// `pair_forest_constraint_residuals.rs`, which has the trace fixtures.
#[cfg(test)]
pub(crate) fn tuple_value_new_with(
    trace: &PoolV1PairForestTraceV1,
    tuple: PoolV1PairCopyTupleV1,
) -> [M31; 16] {
    tuple_value(trace, tuple)
}

#[cfg(test)]
pub(crate) fn tuple_value_pin_with(
    trace: &PoolV1PairForestTraceV1,
    tuple: PoolV1PairCopyTupleV1,
) -> [M31; 16] {
    tuple_value_pin(trace, tuple)
}

#[cfg(test)]
mod pv_aspis_r3d_tuple_cells {
    use super::*;

    /// Every row 0..=1100 (both ends of the late bank, 543/544 and 863/864,
    /// are inside), rows above the u16 range, four starts, every count 0..=16,
    /// both values of `tweak_right`.
    #[test]
    fn pv_aspis_r3d_tuple_cells_matches_pin_body() {
        let mut rows: alloc::vec::Vec<usize> = (0..=1100).collect();
        rows.extend_from_slice(&[65_535, 65_536, 65_536 + 544, 65_536 + 863, 1 << 40, usize::MAX]);
        let (mut late, mut stable) = (0usize, 0usize);
        for &row in &rows {
            for start in [0usize, 1, 4, 12] {
                for count in 0..=16usize {
                    for tweak_right in [false, true] {
                        let new = tuple_cells(row, start, count, tweak_right);
                        assert_eq!(new, tuple_cells_pin(row, start, count, tweak_right));
                        if let PoolV1PairTupleLimbV1::Cell { source, .. } = new.limbs[0] {
                            if source.bank == PoolV1PairTraceBankV1::Late { late += 1 } else { stable += 1 }
                        }
                    }
                }
            }
        }
        assert!(late > 10_000 && stable > 10_000, "{late} {stable}");
    }
}

#[cfg(test)]
mod pv_testgaps_20261115 {
    use super::*;
    use alloc::string::{String,ToString};
fn registry_pin(legacy: Vec<PoolV1PairCopyLinkV1>, schedule: Vec<super::super::pair_tree_hiding::PoolV1PairCopyRowLinkV1>) -> Result<Vec<PoolV1PairCopyLinkV1>, PoolV1PairTraceErrorV1> {
    let mut output = Vec::with_capacity(schedule.len());
    for scheduled in schedule {
        let (producer, consumer, weight) = if path_kind_pin(scheduled.kind) {
            match scheduled.kind {
                PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. } => (
                    tuple_cells_pin(usize::from(scheduled.producer_row), 0, 8, false),
                    tuple_cells_pin(usize::from(scheduled.consumer_row), 1, 8, false),
                    PoolV1PairCopyWeightV1::One,
                ),
                PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. } => (
                    tuple_cells_pin(usize::from(scheduled.producer_row), 0, 8, false),
                    tuple_cells_pin(usize::from(scheduled.consumer_row), 0, 8, false),
                    PoolV1PairCopyWeightV1::One,
                ),
                PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. } => (
                    tuple_cells_pin(usize::from(scheduled.producer_row), 8, 8, false),
                    tuple_cells_pin(usize::from(scheduled.consumer_row), 8, 8, true),
                    PoolV1PairCopyWeightV1::One,
                ),
                _ => return Err(PoolV1PairTraceErrorV1::CopyLayout),
            }
        } else {
            // pv-aspis-rw (extraction rewrite, behaviour unchanged): counted loop
            // in place of `legacy.iter().find(|link| link.kind == scheduled.kind)`
            // (evidence/pv-aspis-rewrite-20261111/notes/02-copy_registry.md).
            let old = &legacy[first_link_of_kind_pin(&legacy, scheduled.kind)
                .ok_or(PoolV1PairTraceErrorV1::CopyLayout)?];
            (
                translate_aux_tuple_pin(old.producer),
                translate_aux_tuple_pin(old.consumer),
                old.weight,
            )
        };
        if producer.row != scheduled.producer_row || consumer.row != scheduled.consumer_row {
            return Err(PoolV1PairTraceErrorV1::CopyLayout);
        }
        let id = output.len() as u16;
        output.push(PoolV1PairCopyLinkV1 {
            id,
            tag: M31(POOL_V1_PAIR_COPY_TAG_BASE_V1 + u32::from(id)),
            kind: scheduled.kind,
            weight,
            producer,
            consumer,
        });
    }
    if output.len() != POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 {
        return Err(PoolV1PairTraceErrorV1::CopyLayout);
    }
    Ok(output)
}
fn path_kind_pin(kind: PoolV1PairCopyRowLinkKindV1) -> bool {
    matches!(
        kind,
        PoolV1PairCopyRowLinkKindV1::PrivatePathCurrent { .. }
            | PoolV1PairCopyRowLinkKindV1::PrivatePathLeft { .. }
            | PoolV1PairCopyRowLinkKindV1::PrivatePathRight { .. }
    )
}
fn tuple_cells_pin(row: usize, start: usize, count: usize, tweak_right: bool) -> PoolV1PairCopyTupleV1 {
    let bank = if (544..864).contains(&row) {
        PoolV1PairTraceBankV1::Late
    } else {
        PoolV1PairTraceBankV1::Stable
    };
    let mut limbs = [PoolV1PairTupleLimbV1::Zero; 16];
    for lane in 0..count {
        let column = start + lane;
        let offset = if tweak_right && lane + 1 == count {
            M31::ZERO.sub(MERKLE_NODE_COMPRESSION_V3_TWEAK)
        } else {
            M31::ZERO
        };
        limbs[lane] = PoolV1PairTupleLimbV1::Cell {
            source: PoolV1PairTraceCellV1 {
                bank,
                cell: TraceCell {
                    row: row as u16,
                    column: column as u8,
                },
            },
            offset,
        };
    }
    PoolV1PairCopyTupleV1 {
        row: row as u16,
        limbs,
    }
}
fn translate_aux_tuple_pin(mut tuple: PoolV1PairCopyTupleV1) -> PoolV1PairCopyTupleV1 {
    if usize::from(tuple.row) >= 864 {
        tuple.row += 48;
    }
    for limb in &mut tuple.limbs {
        if let PoolV1PairTupleLimbV1::Cell { source, .. } = limb {
            if usize::from(source.cell.row) >= 864 {
                source.cell.row += 48;
            }
        }
    }
    tuple
}
fn first_link_of_kind_pin(
    legacy: &[PoolV1PairCopyLinkV1],
    kind: PoolV1PairCopyRowLinkKindV1,
) -> Option<usize> {
    let mut index = 0;
    while index < legacy.len() {
        if legacy[index].kind == kind {
            return Some(index);
        }
        index += 1;
    }
    None
}
    #[test]
    fn forest_copy_link_error_exits() {
        let legacy=build_pool_v1_pair_copy_registry_v1().unwrap();
        let schedule=build_pool_v1_pair_forest_copy_row_schedule_v1().unwrap();
        let mut cases=vec![legacy.clone(),vec![]];
        for cut in [1,7,legacy.len()/2,legacy.len()-1] {cases.push(legacy[..cut].to_vec());cases.push(legacy[cut..].to_vec());}
        cases.push(legacy.iter().rev().copied().collect());
        let mut seed=0x7467_1514u64;
        let mut errors=0;let mut successes=0;
        for registry in cases { for original in &schedule { for damage in 0..4 {
            let mut scheduled=*original;
            seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            if damage==1 {scheduled.producer_row=u16::MAX;}
            if damage==2 {scheduled.consumer_row=seed as u16;}
            if damage==3 {scheduled.producer_row=0;scheduled.consumer_row=0;}
            // A full-size repeated schedule permits the pin's final length check.
            let repeated=vec![scheduled;POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1];
            let old=registry_pin(registry.clone(),repeated).map(|v|v[0]);
            let got=forest_copy_link(&registry,scheduled,0);
            assert_eq!(got,old,"kind {:?} damage {damage}",scheduled.kind);
            if got.is_ok() {successes+=1;} else {errors+=1;}
        }}}
        assert!(errors>100 && successes>100);
    }

fn copy_weight_pin(
    weight: PoolV1PairCopyWeightV1,
    append_index: u64,
    variant: PoolV1PairTraceVariantV1,
) -> M31 {
    match weight {
        PoolV1PairCopyWeightV1::One => M31::ONE,
        PoolV1PairCopyWeightV1::PrivateTransferOnly => M31(u32::from(
            variant == PoolV1PairTraceVariantV1::PrivateTransfer,
        )),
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

    fn caught<T>(f:impl FnOnce()->T)->Result<T,String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|p|{
            if let Some(s)=p.downcast_ref::<String>() {s.clone()} else {p.downcast_ref::<&str>().unwrap().to_string()}
        })
    }
    #[test]
    fn copy_weight_full_shift_domain() {
        for level in 0..=u8::MAX {for index in [0,1,u64::MAX] {for variant in [PoolV1PairTraceVariantV1::PrivateTransfer,PoolV1PairTraceVariantV1::Withdrawal] {
            for weight in [PoolV1PairCopyWeightV1::AppendCurrentLeft{level},PoolV1PairCopyWeightV1::AppendCurrentRight{level}] {
                assert_eq!(caught(||copy_weight(weight,index,variant)),caught(||copy_weight_pin(weight,index,variant)),"level {level} index {index}");
            }
        }}}
    }

}

#[cfg(test)]
fn lane_root_pinned(input: &PoolV1PairInputNoteWitnessV1) -> Result<Digest, PoolV1PairTraceErrorV1> {
    let mut current = input
        .pair_leaf
        .leaf_digest()
        .map_err(PoolV1PairTraceErrorV1::PairLeaf)?;
    for level in 0..20 {
        let sibling = input.membership.siblings[level];
        current = if ((input.membership.index >> level) & 1) == 0 {
            pool_v1_tree_parent(&current, &sibling)
        } else {
            pool_v1_tree_parent(&sibling, &current)
        };
    }
    Ok(current)
}

#[cfg(test)]
fn compile_forest_from_copies_pinned(
    input: &PoolV1PairForestInputNoteWitnessV1,
    out_value: u32,
    recipient: Option<&PoolV1OutputNoteWitnessV1>,
    change: &PoolV1OutputNoteWitnessV1,
    public: ForestPublic,
    lane_anchor: Digest,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    let pair = &input.pair;
    let records = CopyRecords::new(input, out_value, recipient, change, &snapshot, public.asset);
    if pair.pair_leaf.selected_commitment(pair.selected_second) != &records.input_leaf() {
        return Err(PoolV1PairTraceErrorV1::SelectedCommitmentMismatch);
    }
    if records.path_digest(1)
        != pair
            .pair_leaf
            .leaf_digest()
            .map_err(PoolV1PairTraceErrorV1::PairLeaf)?
    {
        return Err(PoolV1PairTraceErrorV1::SelectedCommitmentMismatch);
    }
    if records.path_digest(21) != lane_anchor {
        return Err(PoolV1PairTraceErrorV1::AnchorMismatch);
    }
    let nullifier = records.nullifier();
    if nullifier != public.nullifier
        || nullifier != pool_v1_nullifier(&pair.nullifier_key, &pair.salt)
    {
        return Err(PoolV1PairTraceErrorV1::NullifierMismatch);
    }
    let change_commitment = records.change();
    let recipient_commitment = match public.recipient_commitment {
        Some(expected) => {
            let recipient_commitment = records.recipient();
            if recipient_commitment != expected {
                return Err(PoolV1PairTraceErrorV1::RecipientCommitmentMismatch);
            }
            Some(recipient_commitment)
        }
        None => None,
    };
    if change_commitment != public.change_commitment {
        return Err(PoolV1PairTraceErrorV1::ChangeCommitmentMismatch);
    }
    match recipient_commitment {
        Some(recipient_commitment) => {
            PoolV1PairLeafWitnessV1::two_outputs(recipient_commitment, change_commitment)
        }
        None => PoolV1PairLeafWitnessV1::single_output(change_commitment),
    }
    .map_err(PoolV1PairTraceErrorV1::PairLeaf)?;
    let output_pair = records.output_pair();
    let afterstate = late_append(&records, snapshot, output_pair)?;
    if input
        .super_root_siblings
        .iter()
        .flatten()
        .any(|limb| limb.0 >= aspis_core::field::P)
    {
        return Err(PoolV1PairTraceErrorV1::WitnessDigest);
    }
    let anchor = records.path_digest(24);
    if anchor != public.anchor {
        return Err(PoolV1PairTraceErrorV1::AnchorMismatch);
    }
    let banks = records.banks().ok_or(PoolV1PairTraceErrorV1::Shape)?;
    validate_forest_poseidon_rows(&banks)?;
    let private_directions = core::array::from_fn(|level| {
        M31(if level == 0 {
            u32::from(pair.selected_second)
        } else if level <= 20 {
            (pair.membership.index >> (level - 1)) & 1
        } else {
            u32::from(input.super_root_directions[level - 21])
        })
    });
    let (variant, public_outputs) = match recipient_commitment {
        Some(recipient_commitment) => (
            PoolV1PairTraceVariantV1::PrivateTransfer,
            PoolV1PairTracePublicOutputsV1::PrivateTransfer {
                anchor,
                nullifier,
                recipient_commitment,
                change_commitment,
                output_pair,
            },
        ),
        None => (
            PoolV1PairTraceVariantV1::Withdrawal,
            PoolV1PairTracePublicOutputsV1::Withdrawal {
                anchor,
                nullifier,
                change_commitment,
                output_pair,
            },
        ),
    };
    let CopyBanks {
        mut stable,
        late,
        mut merged,
    } = banks;
    super::fee_conservation::write_partial_bits(&mut stable, POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1);
    super::fee_conservation::write_partial_bits(&mut merged, POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1);
    Ok(PoolV1PairForestMergedC1CompilationV1 {
        public_statement: PoolV1PairLatePublicStatementV1 {
            live_snapshot: snapshot,
            candidate_afterstate: afterstate,
        },
        trace: PoolV1PairForestTraceV1 {
            stable: StateOnlyTraceFoundation { c1: stable },
            late,
            variant,
            private_directions,
            value_bits: [
                value_bits(pair.value),
                value_bits(out_value),
                value_bits(change.value),
            ],
            public_outputs,
            afterstate,
        },
        semantic_c1: StateOnlyTraceFoundation { c1: merged },
    })
}
