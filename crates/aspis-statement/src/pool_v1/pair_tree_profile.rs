//! Production-inactive source contract for the staged Pool pair-tree profile.
//!
//! This module freezes the three design gates which must be source-bound
//! before the profile can be enabled by verifier dispatch:
//!
//! * an empty second slot is algebraically distinguished from an occupied one;
//! * the historical membership anchor is separate from the exact live append
//!   snapshot, whose complete account-derived image and candidate afterstate
//!   are absorbed before the C1 root and batching challenges; and
//! * the 1,024-row trace allocates exactly 976 semantic rows and retains the
//!   deployed degree-27 cap.
//!
//! Nothing in this module adds a dispatch tag, registry release, account
//! decoder, prover, verifier, or state mutation path.

use alloc::boxed::Box;

use aspis_core::{
    field::{M31, P},
    transcript::{label, Transcript},
};

use crate::{decode_digest_canonical, encode_digest_canonical, poseidon2::Digest};

use super::{
    decode_pool_v1_pair_verified_afterstate_v1, encode_pool_v1_pair_verified_afterstate_v1,
    PoolV1PairVerifiedAfterstateV1, PoolV1PairVerifierTransportErrorV1,
    POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES,
};
use super::{pool_v1_tree_parent, POOL_V1_TREE_DEPTH};

pub const POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION: u8 = 1;
pub const POOL_V1_PAIR_TREE_DEPTH: usize = POOL_V1_TREE_DEPTH;
pub const POOL_V1_PAIR_NOTE_DEPTH: usize = POOL_V1_PAIR_TREE_DEPTH + 1;
pub const POOL_V1_PAIR_CAPACITY: u64 = 1u64 << POOL_V1_PAIR_TREE_DEPTH;
pub const POOL_V1_PAIR_NOTE_SLOT_CAPACITY: u64 = 2 * POOL_V1_PAIR_CAPACITY;
pub const POOL_V1_PAIR_SECOND_SENTINEL_LANE: usize = 7;

/// Explicitly distinct from the ordinary single-note Pool V1 storage format.
/// A state account may use one format or the other; no profile may reinterpret
/// an existing root across this boundary.
pub const POOL_V1_PAIR_TREE_FORMAT_BINDING: [u8; 32] = [
    b'A',
    b'S',
    b'P',
    b'P',
    b'A',
    b'I',
    b'R',
    b'1',
    POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION,
    POOL_V1_PAIR_TREE_DEPTH as u8,
    POOL_V1_PAIR_NOTE_DEPTH as u8,
    POOL_V1_PAIR_SECOND_SENTINEL_LANE as u8,
    1, // first slot is always occupied
    1, // second occupancy is an algebraic zero test
    1, // empty second commitment is the all-zero digest
    1, // spend relation checks selected occupancy equals one
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolV1PairLeafErrorV1 {
    NonCanonicalCommitment,
    NonCanonicalOccupancy,
    NonCanonicalInverse,
    OccupancyNotBoolean,
    SentinelInverseMismatch,
    EmptyInverseNonZero,
    EmptyCommitmentNonZero,
    OccupiedSentinelZero,
    SelectedSlotEmpty,
}

/// Private algebraic witness for one public pair-tree leaf.
///
/// The public leaf digest commits only to the ordered pair of complete note
/// commitments. `second_occupied` and `second_occupancy_inverse` are relation
/// witnesses which prove whether that already-committed second digest is the
/// canonical empty digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairLeafWitnessV1 {
    pub first_commitment: Digest,
    pub second_occupied: M31,
    pub second_commitment: Digest,
    pub second_occupancy_inverse: M31,
}

#[inline]
pub(crate) fn digest_is_canonical(value: &Digest) -> bool {
    let mut i = 0;
    while i < value.len() {
        if value[i].0 >= P {
            return false;
        }
        i += 1;
    }
    true
}

impl PoolV1PairLeafWitnessV1 {
    #[inline]
    pub fn second_sentinel(&self) -> M31 {
        self.second_commitment[POOL_V1_PAIR_SECOND_SENTINEL_LANE]
    }

    /// Check the literal field equations mirrored by
    /// `V7PairLeafOccupancy.PairLeaf.Valid`.
    pub fn validate(&self) -> Result<(), PoolV1PairLeafErrorV1> {
        if !digest_is_canonical(&self.first_commitment)
            || !digest_is_canonical(&self.second_commitment)
        {
            return Err(PoolV1PairLeafErrorV1::NonCanonicalCommitment);
        }
        if self.second_occupied.0 >= P {
            return Err(PoolV1PairLeafErrorV1::NonCanonicalOccupancy);
        }
        if self.second_occupancy_inverse.0 >= P {
            return Err(PoolV1PairLeafErrorV1::NonCanonicalInverse);
        }

        let one_minus_occupied = M31::ONE.sub(self.second_occupied);
        if self.second_occupied.mul(self.second_occupied.sub(M31::ONE)) != M31::ZERO {
            return Err(PoolV1PairLeafErrorV1::OccupancyNotBoolean);
        }
        if self.second_sentinel().mul(self.second_occupancy_inverse) != self.second_occupied {
            return Err(PoolV1PairLeafErrorV1::SentinelInverseMismatch);
        }
        if one_minus_occupied.mul(self.second_occupancy_inverse) != M31::ZERO {
            return Err(PoolV1PairLeafErrorV1::EmptyInverseNonZero);
        }
        // Translatable form (the tools reject: closure in `iter().any`): the eight products written out, left to right, stopping
        // at the first non-zero one as `any` did (they have no effect).
        let c = &self.second_commitment;
        if one_minus_occupied.mul(c[0]) != M31::ZERO
            || one_minus_occupied.mul(c[1]) != M31::ZERO
            || one_minus_occupied.mul(c[2]) != M31::ZERO
            || one_minus_occupied.mul(c[3]) != M31::ZERO
            || one_minus_occupied.mul(c[4]) != M31::ZERO
            || one_minus_occupied.mul(c[5]) != M31::ZERO
            || one_minus_occupied.mul(c[6]) != M31::ZERO
            || one_minus_occupied.mul(c[7]) != M31::ZERO
        {
            return Err(PoolV1PairLeafErrorV1::EmptyCommitmentNonZero);
        }
        if self.second_occupied == M31::ONE && self.second_sentinel() == M31::ZERO {
            return Err(PoolV1PairLeafErrorV1::OccupiedSentinelZero);
        }
        Ok(())
    }

    /// Exact one-permutation pair-leaf preimage. Occupancy metadata is not an
    /// uncommitted public convention: validity makes it the zero test of the
    /// committed second digest.
    #[inline]
    pub fn leaf_digest(&self) -> Result<Digest, PoolV1PairLeafErrorV1> {
        self.validate()?;
        Ok(pool_v1_tree_parent(
            &self.first_commitment,
            &self.second_commitment,
        ))
    }

    #[inline]
    pub fn selected_commitment(&self, second_slot: bool) -> &Digest {
        if second_slot {
            &self.second_commitment
        } else {
            &self.first_commitment
        }
    }

    /// Relation-level spend gate. Merkle membership alone is insufficient.
    pub fn require_selected_spendable(
        &self,
        second_slot: bool,
    ) -> Result<(), PoolV1PairLeafErrorV1> {
        self.validate()?;
        if second_slot && self.second_occupied != M31::ONE {
            return Err(PoolV1PairLeafErrorV1::SelectedSlotEmpty);
        }
        Ok(())
    }

    pub fn single_output(first_commitment: Digest) -> Result<Self, PoolV1PairLeafErrorV1> {
        let result = Self {
            first_commitment,
            second_occupied: M31::ZERO,
            second_commitment: [M31::ZERO; 8],
            second_occupancy_inverse: M31::ZERO,
        };
        result.validate()?;
        Ok(result)
    }

    /// Build a two-output witness. A zero sentinel is a retry condition for
    /// note-salt generation, never an empty-slot hash/preimage assumption.
    pub fn two_outputs(
        first_commitment: Digest,
        second_commitment: Digest,
    ) -> Result<Self, PoolV1PairLeafErrorV1> {
        if !digest_is_canonical(&first_commitment) || !digest_is_canonical(&second_commitment) {
            return Err(PoolV1PairLeafErrorV1::NonCanonicalCommitment);
        }
        let sentinel = second_commitment[POOL_V1_PAIR_SECOND_SENTINEL_LANE];
        if sentinel == M31::ZERO {
            return Err(PoolV1PairLeafErrorV1::OccupiedSentinelZero);
        }
        let result = Self {
            first_commitment,
            second_occupied: M31::ONE,
            second_commitment,
            second_occupancy_inverse: sentinel.inv(),
        };
        result.validate()?;
        Ok(result)
    }
}

// Exact candidate trace geometry.

pub const POOL_V1_PAIR_TRACE_ROWS: usize = 1 << 10;
pub const POOL_V1_PAIR_TRACE_COLUMNS: usize = 16;
pub const POOL_V1_PAIR_TRACE_BLOCK_ROWS: usize = 16;
pub const POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS: usize = 34;
pub const POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS: usize = 20;
pub const POOL_V1_PAIR_POSEIDON_BLOCKS: usize =
    POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS + POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS;
pub const POOL_V1_PAIR_PRIVATE_DIRECTIONS: usize = 21;
pub const POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK: usize = 4;
/// Rotate the four path bases to local rows 1,3,5,7. Their successors are
/// 2,4,6,8 and their xor-12 siblings are 13,15,9,11. This preserves the
/// exact three-row certificate geometry while leaving local rows 0 and 12
/// relation-free for the full-view masking rank.
pub const POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET: usize = 1;
pub const POOL_V1_PAIR_PATH_AUX_BLOCKS: usize = 6;
pub const POOL_V1_PAIR_VALUE_AUX_BLOCKS: usize = 1;
pub const POOL_V1_PAIR_ALLOCATED_BLOCKS: usize =
    POOL_V1_PAIR_POSEIDON_BLOCKS + POOL_V1_PAIR_PATH_AUX_BLOCKS + POOL_V1_PAIR_VALUE_AUX_BLOCKS;
pub const POOL_V1_PAIR_ALLOCATED_ROWS: usize =
    POOL_V1_PAIR_ALLOCATED_BLOCKS * POOL_V1_PAIR_TRACE_BLOCK_ROWS;
pub const POOL_V1_PAIR_UNALLOCATED_SEMANTIC_ROWS: usize =
    POOL_V1_PAIR_TRACE_ROWS - POOL_V1_PAIR_ALLOCATED_ROWS;
pub const POOL_V1_PAIR_POSEIDON_ROW_END: usize =
    POOL_V1_PAIR_POSEIDON_BLOCKS * POOL_V1_PAIR_TRACE_BLOCK_ROWS;
pub const POOL_V1_PAIR_PATH_AUX_ROW_START: usize = POOL_V1_PAIR_POSEIDON_ROW_END;
pub const POOL_V1_PAIR_PATH_AUX_ROW_END: usize =
    POOL_V1_PAIR_PATH_AUX_ROW_START + POOL_V1_PAIR_PATH_AUX_BLOCKS * POOL_V1_PAIR_TRACE_BLOCK_ROWS;
pub const POOL_V1_PAIR_VALUE_AUX_ROW_START: usize = POOL_V1_PAIR_PATH_AUX_ROW_END;
pub const POOL_V1_PAIR_SEMANTIC_ROW_END: usize = POOL_V1_PAIR_ALLOCATED_ROWS;
/// The historical input pair and newly appended output pair require distinct
/// occupancy witnesses. Both rows store `(occupied, inverse, C[0..8))`, so
/// the zero-test and all eight empty-slot equations are row-local. The input
/// row additionally stores the selected-side bit in column 10, allowing the
/// spend relation to enforce `selected_second * (1 - occupied) = 0` locally.
pub const POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW: usize = POOL_V1_PAIR_VALUE_AUX_ROW_START + 9;
pub const POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW: usize = POOL_V1_PAIR_VALUE_AUX_ROW_START + 10;
pub const POOL_V1_PAIR_OCCUPANCY_BIT_COLUMN: usize = 0;
pub const POOL_V1_PAIR_OCCUPANCY_INVERSE_COLUMN: usize = 1;
pub const POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START: usize = 2;
pub const POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END: usize =
    POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START + 8;
pub const POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN: usize =
    POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END;

pub const POOL_V1_PAIR_POSEIDON_INTRINSIC_DEGREE: usize = 25;
pub const POOL_V1_PAIR_NEW_RESIDUAL_MAX_INTRINSIC_DEGREE: usize = 2;
pub const POOL_V1_PAIR_SELECTOR_DEGREE_OVERHEAD: usize = 1;
pub const POOL_V1_PAIR_ZEROCHECK_DEGREE_OVERHEAD: usize = 1;
pub const POOL_V1_PAIR_MAX_DEPLOYED_DEGREE: usize = POOL_V1_PAIR_POSEIDON_INTRINSIC_DEGREE
    + POOL_V1_PAIR_SELECTOR_DEGREE_OVERHEAD
    + POOL_V1_PAIR_ZEROCHECK_DEGREE_OVERHEAD;

/// Root roles are intentionally distinct. The historical anchor may be any
/// retained pair-tree root accepted by history; the live append snapshot must
/// be the exact current Pool account image at execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairHistoricalMembershipAnchorV1 {
    pub sequence: u64,
    pub root: Digest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PoolV1PairTranscriptStepV1 {
    StableStatement = 0,
    StageARoot = 1,
    Lambda = 2,
    Chi = 3,
    LiveAppendSnapshot = 4,
    StageBRoot = 5,
    BatchingChallenges = 6,
}

pub const POOL_V1_PAIR_STAGED_TRANSCRIPT_PREFIX_V1: [PoolV1PairTranscriptStepV1; 7] = [
    PoolV1PairTranscriptStepV1::StableStatement,
    PoolV1PairTranscriptStepV1::StageARoot,
    PoolV1PairTranscriptStepV1::Lambda,
    PoolV1PairTranscriptStepV1::Chi,
    PoolV1PairTranscriptStepV1::LiveAppendSnapshot,
    PoolV1PairTranscriptStepV1::StageBRoot,
    PoolV1PairTranscriptStepV1::BatchingChallenges,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolV1PairPoseidonBlockRoleV1 {
    OwnerKey,
    InputNote(u8),
    InputPair,
    InputTreePath(u8),
    Nullifier(u8),
    RecipientNote(u8),
    ChangeNote(u8),
    OutputPair,
    AppendTreePath(u8),
}

pub const fn pool_v1_pair_poseidon_block_role_v1(
    block: usize,
) -> Option<PoolV1PairPoseidonBlockRoleV1> {
    match block {
        0 => Some(PoolV1PairPoseidonBlockRoleV1::OwnerKey),
        1..=3 => Some(PoolV1PairPoseidonBlockRoleV1::InputNote((block - 1) as u8)),
        4 => Some(PoolV1PairPoseidonBlockRoleV1::InputPair),
        5..=24 => Some(PoolV1PairPoseidonBlockRoleV1::InputTreePath(
            (block - 5) as u8,
        )),
        25..=26 => Some(PoolV1PairPoseidonBlockRoleV1::Nullifier((block - 25) as u8)),
        27..=29 => Some(PoolV1PairPoseidonBlockRoleV1::RecipientNote(
            (block - 27) as u8,
        )),
        30..=32 => Some(PoolV1PairPoseidonBlockRoleV1::ChangeNote(
            (block - 30) as u8,
        )),
        33 => Some(PoolV1PairPoseidonBlockRoleV1::OutputPair),
        34..=53 => Some(PoolV1PairPoseidonBlockRoleV1::AppendTreePath(
            (block - 34) as u8,
        )),
        _ => None,
    }
}

pub const fn pool_v1_pair_path_base_row_v1(level: usize) -> Option<usize> {
    if level >= POOL_V1_PAIR_PRIVATE_DIRECTIONS {
        return None;
    }
    Some(
        POOL_V1_PAIR_PATH_AUX_ROW_START
            + (level / POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK) * POOL_V1_PAIR_TRACE_BLOCK_ROWS
            + POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET
            + 2 * (level % POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK),
    )
}

const _: () = assert!(POOL_V1_PAIR_TREE_DEPTH == 20);
const _: () = assert!(POOL_V1_PAIR_NOTE_DEPTH == 21);
const _: () = assert!(POOL_V1_PAIR_POSEIDON_BLOCKS == 54);
const _: () = assert!(POOL_V1_PAIR_PATH_AUX_BLOCKS == 6);
const _: () = assert!(POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET == 1);
const _: () = assert!(POOL_V1_PAIR_ALLOCATED_BLOCKS == 61);
const _: () = assert!(POOL_V1_PAIR_POSEIDON_ROW_END == 864);
const _: () = assert!(POOL_V1_PAIR_PATH_AUX_ROW_END == 960);
const _: () = assert!(POOL_V1_PAIR_VALUE_AUX_ROW_START == 960);
const _: () = assert!(POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW == 969);
const _: () = assert!(POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW == 970);
const _: () = assert!(POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END == 10);
const _: () = assert!(POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN == 10);
const _: () = assert!(POOL_V1_PAIR_SEMANTIC_ROW_END == 976);
const _: () = assert!(POOL_V1_PAIR_UNALLOCATED_SEMANTIC_ROWS == 48);
const _: () = assert!(POOL_V1_PAIR_NEW_RESIDUAL_MAX_INTRINSIC_DEGREE <= 2);
const _: () = assert!(POOL_V1_PAIR_MAX_DEPLOYED_DEGREE == 27);

// Exact late-bound live snapshot.

pub const POOL_V1_PAIR_LIVE_SNAPSHOT_MAGIC: [u8; 8] = *b"ASPLIVE1";
pub const POOL_V1_PAIR_LIVE_SNAPSHOT_VERSION: u8 = 1;
pub const POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES: usize = 800;
/// One canonical public record for the merged-bank pair profile. The old
/// account image and candidate ASJA afterstate are bound before the C1 root
/// and therefore before the copy-compression challenges.
pub const POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_MAGIC: [u8; 8] = *b"ASPLATE1";
pub const POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_VERSION: u8 = 1;
pub const POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_ITEM_COUNT: u8 = 2;
pub const POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES: usize = 32;
pub const POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES: usize =
    POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES
        + POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES
        + POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
pub const POOL_V1_PAIR_PUBLIC_STATEMENT_TRANSCRIPT_DOMAIN: &[u8] =
    b"aspis:pool-v1:pair-tree:public-statement:merged-c1:logical29:proof30504:pre-c1-root:v3";

const _: () = assert!(POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES == 688);
const _: () = assert!(POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES == 1_520);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairLiveSnapshotV1 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub sequence: u64,
    pub next_pair_index: u64,
    pub current_root: Digest,
    pub frontier: [Digest; POOL_V1_PAIR_TREE_DEPTH],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairLatePublicStatementV1 {
    pub live_snapshot: PoolV1PairLiveSnapshotV1,
    /// One appended pair advances the pair index by one even though a private
    /// transfer fills two commitment slots (note indices `2i` and `2i+1`).
    pub candidate_afterstate: PoolV1PairVerifiedAfterstateV1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolV1PairLatePublicStatementErrorV1 {
    WrongLength,
    WrongMagic,
    WrongVersion,
    WrongItemCount,
    WrongHeaderLength,
    WrongSnapshotLength,
    WrongAfterstateLength,
    WrongTotalLength,
    NonZeroReserved,
    Snapshot(PoolV1PairLiveSnapshotErrorV1),
    Afterstate(PoolV1PairVerifierTransportErrorV1),
    AfterstateIndexMismatch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolV1PairLiveSnapshotErrorV1 {
    WrongLength,
    WrongMagic,
    WrongVersion,
    WrongFormatBinding,
    NonZeroReserved,
    ZeroRequiredBinding,
    SequenceIndexMismatch,
    TreeFull,
    NonCanonicalDigest,
}

fn validate_pool_v1_pair_live_snapshot_v1(
    snapshot: &PoolV1PairLiveSnapshotV1,
) -> Result<(), PoolV1PairLiveSnapshotErrorV1> {
    if snapshot.pool == [0u8; 32] || snapshot.deployment_domain == [0u8; 32] {
        return Err(PoolV1PairLiveSnapshotErrorV1::ZeroRequiredBinding);
    }
    if snapshot.sequence != snapshot.next_pair_index {
        return Err(PoolV1PairLiveSnapshotErrorV1::SequenceIndexMismatch);
    }
    if snapshot.next_pair_index >= POOL_V1_PAIR_CAPACITY {
        return Err(PoolV1PairLiveSnapshotErrorV1::TreeFull);
    }
    if !digest_is_canonical(&snapshot.current_root) {
        return Err(PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest);
    }
    let mut level = 0;
    while level < snapshot.frontier.len() {
        if !digest_is_canonical(&snapshot.frontier[level]) {
            return Err(PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest);
        }
        level += 1;
    }
    Ok(())
}

pub fn encode_pool_v1_pair_live_snapshot_v1(
    snapshot: &PoolV1PairLiveSnapshotV1,
    output: &mut [u8],
) -> Result<(), PoolV1PairLiveSnapshotErrorV1> {
    if output.len() != POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES {
        return Err(PoolV1PairLiveSnapshotErrorV1::WrongLength);
    }
    validate_pool_v1_pair_live_snapshot_v1(snapshot)?;

    output.fill(0);
    output[..8].copy_from_slice(&POOL_V1_PAIR_LIVE_SNAPSHOT_MAGIC);
    output[8] = POOL_V1_PAIR_LIVE_SNAPSHOT_VERSION;
    output[16..48].copy_from_slice(&POOL_V1_PAIR_TREE_FORMAT_BINDING);
    output[48..80].copy_from_slice(&snapshot.pool);
    output[80..112].copy_from_slice(&snapshot.deployment_domain);
    output[112..120].copy_from_slice(&snapshot.sequence.to_le_bytes());
    output[120..128].copy_from_slice(&snapshot.next_pair_index.to_le_bytes());
    output[128..160].copy_from_slice(&encode_digest_canonical(&snapshot.current_root));
    for (level, node) in snapshot.frontier.iter().enumerate() {
        let start = 160 + 32 * level;
        output[start..start + 32].copy_from_slice(&encode_digest_canonical(node));
    }
    Ok(())
}

pub fn decode_pool_v1_pair_live_snapshot_v1(
    bytes: &[u8],
) -> Result<PoolV1PairLiveSnapshotV1, PoolV1PairLiveSnapshotErrorV1> {
    if bytes.len() != POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES {
        return Err(PoolV1PairLiveSnapshotErrorV1::WrongLength);
    }
    if bytes[..8] != POOL_V1_PAIR_LIVE_SNAPSHOT_MAGIC[0..8] {
        return Err(PoolV1PairLiveSnapshotErrorV1::WrongMagic);
    }
    if bytes[8] != POOL_V1_PAIR_LIVE_SNAPSHOT_VERSION {
        return Err(PoolV1PairLiveSnapshotErrorV1::WrongVersion);
    }
    if bytes[9] != 0
        || bytes[10] != 0
        || bytes[11] != 0
        || bytes[12] != 0
        || bytes[13] != 0
        || bytes[14] != 0
        || bytes[15] != 0
    {
        return Err(PoolV1PairLiveSnapshotErrorV1::NonZeroReserved);
    }
    if bytes[16..48] != POOL_V1_PAIR_TREE_FORMAT_BINDING[0..32] {
        return Err(PoolV1PairLiveSnapshotErrorV1::WrongFormatBinding);
    }
    let current_root = decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
        bytes[128..160].try_into(),
    ))
    .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?;
    let frontier = decode_live_snapshot_frontier_v1(bytes)?;
    let snapshot = PoolV1PairLiveSnapshotV1 {
        pool: crate::atomic_statement::unwrap_fixed_slice(bytes[48..80].try_into()),
        deployment_domain: crate::atomic_statement::unwrap_fixed_slice(bytes[80..112].try_into()),
        sequence: u64::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
            bytes[112..120].try_into(),
        )),
        next_pair_index: u64::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
            bytes[120..128].try_into(),
        )),
        current_root,
        frontier,
    };
    validate_pool_v1_pair_live_snapshot_v1(&snapshot)?;
    Ok(snapshot)
}

pub fn encode_pool_v1_pair_late_public_statement_v1(
    statement: &PoolV1PairLatePublicStatementV1,
    output: &mut [u8],
) -> Result<(), PoolV1PairLatePublicStatementErrorV1> {
    if output.len() != POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongLength);
    }
    if match statement.live_snapshot.next_pair_index.checked_add(1) {
        Some(next) => next != statement.candidate_afterstate.next_pair_index,
        None => true,
    } {
        return Err(PoolV1PairLatePublicStatementErrorV1::AfterstateIndexMismatch);
    }
    output.fill(0);
    output[..8].copy_from_slice(&POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_MAGIC);
    output[8] = POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_VERSION;
    output[9] = POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_ITEM_COUNT;
    output[10..12]
        .copy_from_slice(&(POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES as u16).to_le_bytes());
    output[12..16].copy_from_slice(&(POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES as u32).to_le_bytes());
    output[16..20].copy_from_slice(&(POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES as u32).to_le_bytes());
    output[20..24]
        .copy_from_slice(&(POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES as u32).to_le_bytes());
    encode_pool_v1_pair_live_snapshot_v1(
        &statement.live_snapshot,
        &mut output[32..32 + POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES],
    )
    .map_err(|error| PoolV1PairLatePublicStatementErrorV1::Snapshot(error))?;
    let encoded_afterstate =
        encode_pool_v1_pair_verified_afterstate_v1(&statement.candidate_afterstate)
            .map_err(|error| PoolV1PairLatePublicStatementErrorV1::Afterstate(error))?;
    output[32 + POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES..].copy_from_slice(&encoded_afterstate);
    Ok(())
}

#[inline(never)]
fn decode_pair_live_snapshot_boxed_v1(
    bytes: &[u8],
) -> Result<Box<PoolV1PairLiveSnapshotV1>, PoolV1PairLatePublicStatementErrorV1> {
    Ok(Box::new(
        decode_pool_v1_pair_live_snapshot_v1(bytes)
            .map_err(PoolV1PairLatePublicStatementErrorV1::Snapshot)?,
    ))
}

#[inline(never)]
fn decode_pair_afterstate_boxed_v1(
    bytes: &[u8],
) -> Result<Box<PoolV1PairVerifiedAfterstateV1>, PoolV1PairLatePublicStatementErrorV1> {
    Ok(Box::new(
        decode_pool_v1_pair_verified_afterstate_v1(bytes)
            .map_err(PoolV1PairLatePublicStatementErrorV1::Afterstate)?,
    ))
}

pub(crate) fn decode_pool_v1_pair_late_public_statement_boxed_v1(
    bytes: &[u8],
) -> Result<Box<PoolV1PairLatePublicStatementV1>, PoolV1PairLatePublicStatementErrorV1> {
    if bytes.len() != POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongLength);
    }
    if bytes[..8] != POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_MAGIC[0..8] {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongMagic);
    }
    if bytes[8] != POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_VERSION {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongVersion);
    }
    if bytes[9] != POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_ITEM_COUNT {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongItemCount);
    }
    if u16::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
        bytes[10..12].try_into(),
    )) as usize
        != POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES
    {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongHeaderLength);
    }
    if u32::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
        bytes[12..16].try_into(),
    )) as usize
        != POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES
    {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongSnapshotLength);
    }
    if u32::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
        bytes[16..20].try_into(),
    )) as usize
        != POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
    {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongAfterstateLength);
    }
    if u32::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
        bytes[20..24].try_into(),
    )) as usize
        != POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES
    {
        return Err(PoolV1PairLatePublicStatementErrorV1::WrongTotalLength);
    }
    if bytes[24] != 0
        || bytes[25] != 0
        || bytes[26] != 0
        || bytes[27] != 0
        || bytes[28] != 0
        || bytes[29] != 0
        || bytes[30] != 0
        || bytes[31] != 0
    {
        return Err(PoolV1PairLatePublicStatementErrorV1::NonZeroReserved);
    }
    let live_snapshot =
        decode_pair_live_snapshot_boxed_v1(&bytes[32..32 + POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES])?;
    let candidate_afterstate =
        decode_pair_afterstate_boxed_v1(&bytes[32 + POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES..])?;
    if match live_snapshot.next_pair_index.checked_add(1) {
        Some(next) => next != candidate_afterstate.next_pair_index,
        None => true,
    } {
        return Err(PoolV1PairLatePublicStatementErrorV1::AfterstateIndexMismatch);
    }
    Ok(Box::new(PoolV1PairLatePublicStatementV1 {
        live_snapshot: *live_snapshot,
        candidate_afterstate: *candidate_afterstate,
    }))
}

pub fn decode_pool_v1_pair_late_public_statement_v1(
    bytes: &[u8],
) -> Result<PoolV1PairLatePublicStatementV1, PoolV1PairLatePublicStatementErrorV1> {
    Ok(*decode_pool_v1_pair_late_public_statement_boxed_v1(bytes)?)
}

/// Bind one complete framed statement before the C1 root and before lambda
/// and chi. No late trace commitment may be selected between this call and
/// those challenges in the merged-bank profile.
pub fn absorb_pool_v1_pair_public_statement_before_c1_root_v1(
    transcript: &mut Transcript,
    bytes: &[u8],
) -> Result<PoolV1PairLatePublicStatementV1, PoolV1PairLatePublicStatementErrorV1> {
    let statement = decode_pool_v1_pair_late_public_statement_v1(bytes)?;
    transcript.absorb_two(
        label::V7_PAIR_LIVE_APPEND_SNAPSHOT,
        POOL_V1_PAIR_PUBLIC_STATEMENT_TRANSCRIPT_DOMAIN,
        bytes,
    );
    Ok(statement)
}

/// The twenty frontier digests of a live snapshot, read in level order from
/// `160 + 32 * level`; the first non-canonical digest is reported.
/// Translator-shaped (Aspis translatability pass): one index loop, nothing
/// after it but the result. The caller has checked the length.
fn decode_live_snapshot_frontier_v1(
    bytes: &[u8],
) -> Result<[Digest; POOL_V1_PAIR_TREE_DEPTH], PoolV1PairLiveSnapshotErrorV1> {
    let mut frontier = [[aspis_core::field::M31::ZERO; 8]; POOL_V1_PAIR_TREE_DEPTH];
    let mut level = 0;
    while level < POOL_V1_PAIR_TREE_DEPTH {
        let start = 160 + 32 * level;
        frontier[level] = decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
            bytes[start..start + 32].try_into(),
        ))
        .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?;
        level += 1;
    }
    Ok(frontier)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest as _, Sha256};

    fn sha256(inputs: &[&[u8]]) -> [u8; 32] {
        let mut hasher = Sha256::new();
        for input in inputs {
            hasher.update(input);
        }
        hasher.finalize().into()
    }

    fn digest(seed: u32) -> Digest {
        core::array::from_fn(|lane| M31(seed + lane as u32 + 1))
    }

    #[test]
    fn empty_and_occupied_slots_are_algebraically_distinct() {
        let first = digest(10);
        let empty = PoolV1PairLeafWitnessV1::single_output(first).unwrap();
        assert_eq!(empty.validate(), Ok(()));
        assert_eq!(
            empty.require_selected_spendable(true),
            Err(PoolV1PairLeafErrorV1::SelectedSlotEmpty)
        );
        assert_eq!(
            empty.leaf_digest().unwrap(),
            pool_v1_tree_parent(&first, &[M31::ZERO; 8])
        );

        let occupied = PoolV1PairLeafWitnessV1::two_outputs(first, digest(100)).unwrap();
        assert_eq!(occupied.second_occupied, M31::ONE);
        assert_eq!(occupied.validate(), Ok(()));
        assert_eq!(occupied.require_selected_spendable(true), Ok(()));
    }

    #[test]
    fn occupied_zero_sentinel_is_a_retry_not_an_empty_hash_assumption() {
        let mut second = digest(100);
        second[POOL_V1_PAIR_SECOND_SENTINEL_LANE] = M31::ZERO;
        assert_eq!(
            PoolV1PairLeafWitnessV1::two_outputs(digest(10), second),
            Err(PoolV1PairLeafErrorV1::OccupiedSentinelZero)
        );
    }

    #[test]
    fn occupancy_cannot_be_changed_without_invalidating_the_same_pair_preimage() {
        let occupied = PoolV1PairLeafWitnessV1::two_outputs(digest(10), digest(100)).unwrap();
        let mut claimed_empty = occupied;
        claimed_empty.second_occupied = M31::ZERO;
        claimed_empty.second_occupancy_inverse = M31::ZERO;
        assert_eq!(
            claimed_empty.validate(),
            Err(PoolV1PairLeafErrorV1::EmptyCommitmentNonZero)
        );
    }

    #[test]
    fn exact_trace_boundaries_and_degree_cap_are_source_frozen() {
        assert_eq!(
            pool_v1_pair_poseidon_block_role_v1(0),
            Some(PoolV1PairPoseidonBlockRoleV1::OwnerKey)
        );
        assert_eq!(
            pool_v1_pair_poseidon_block_role_v1(33),
            Some(PoolV1PairPoseidonBlockRoleV1::OutputPair)
        );
        assert_eq!(
            pool_v1_pair_poseidon_block_role_v1(53),
            Some(PoolV1PairPoseidonBlockRoleV1::AppendTreePath(19))
        );
        assert_eq!(pool_v1_pair_poseidon_block_role_v1(54), None);
        assert_eq!(pool_v1_pair_path_base_row_v1(0), Some(865));
        assert_eq!(pool_v1_pair_path_base_row_v1(20), Some(945));
        assert_eq!(pool_v1_pair_path_base_row_v1(21), None);
        assert_eq!(POOL_V1_PAIR_SEMANTIC_ROW_END, 976);
        assert_eq!(POOL_V1_PAIR_UNALLOCATED_SEMANTIC_ROWS, 48);
        assert_eq!(POOL_V1_PAIR_MAX_DEPLOYED_DEGREE, 27);
        assert_eq!(POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW, 969);
        assert_eq!(POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW, 970);
        assert_eq!(POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END, 10);
        assert_eq!(
            POOL_V1_PAIR_STAGED_TRANSCRIPT_PREFIX_V1[4],
            PoolV1PairTranscriptStepV1::LiveAppendSnapshot
        );
    }

    #[test]
    fn live_snapshot_encoding_is_exact_and_rejects_stale_shape() {
        let snapshot = PoolV1PairLiveSnapshotV1 {
            pool: [1u8; 32],
            deployment_domain: [2u8; 32],
            sequence: 73,
            next_pair_index: 73,
            current_root: digest(300),
            frontier: core::array::from_fn(|level| digest(400 + 10 * level as u32)),
        };
        let mut encoded = [0u8; POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES];
        encode_pool_v1_pair_live_snapshot_v1(&snapshot, &mut encoded).unwrap();
        assert_eq!(&encoded[..8], &POOL_V1_PAIR_LIVE_SNAPSHOT_MAGIC);
        assert_eq!(&encoded[16..48], &POOL_V1_PAIR_TREE_FORMAT_BINDING);
        assert_eq!(
            u64::from_le_bytes(encoded[112..120].try_into().unwrap()),
            73
        );
        assert_eq!(
            u64::from_le_bytes(encoded[120..128].try_into().unwrap()),
            73
        );
        assert_eq!(
            &encoded[768..800],
            &encode_digest_canonical(&snapshot.frontier[19])
        );
        assert_eq!(decode_pool_v1_pair_live_snapshot_v1(&encoded), Ok(snapshot));

        let mut stale = snapshot;
        stale.sequence += 1;
        assert_eq!(
            encode_pool_v1_pair_live_snapshot_v1(&stale, &mut encoded),
            Err(PoolV1PairLiveSnapshotErrorV1::SequenceIndexMismatch)
        );
    }

    fn late_statement() -> PoolV1PairLatePublicStatementV1 {
        PoolV1PairLatePublicStatementV1 {
            live_snapshot: PoolV1PairLiveSnapshotV1 {
                pool: [1u8; 32],
                deployment_domain: [2u8; 32],
                sequence: 73,
                next_pair_index: 73,
                current_root: digest(300),
                frontier: core::array::from_fn(|level| digest(400 + 10 * level as u32)),
            },
            candidate_afterstate: PoolV1PairVerifiedAfterstateV1 {
                next_pair_index: 74,
                next_root: digest(700),
                next_frontier: core::array::from_fn(|level| digest(800 + 10 * level as u32)),
            },
        }
    }

    fn merged_c1_transcript(bytes: &[u8]) -> [u8; 32] {
        let mut transcript = Transcript::new(sha256);
        transcript.absorb(label::PROFILE, b"merged-c1-pair-public-statement-kat");
        absorb_pool_v1_pair_public_statement_before_c1_root_v1(&mut transcript, bytes).unwrap();
        transcript.absorb(label::ROOT, &[0x51; 26]);
        let _lambda = transcript.challenge_qm31().unwrap();
        let _chi = transcript.challenge_qm31().unwrap();
        transcript.diagnostic_state()
    }

    #[test]
    fn pair_public_statement_layout_roundtrip_and_pre_root_transcript_kat() {
        let statement = late_statement();
        let mut encoded = [0u8; POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES];
        encode_pool_v1_pair_late_public_statement_v1(&statement, &mut encoded).unwrap();
        assert_eq!(&encoded[..8], b"ASPLATE1");
        assert_eq!(encoded[8], 1);
        assert_eq!(encoded[9], 2);
        assert_eq!(u16::from_le_bytes(encoded[10..12].try_into().unwrap()), 32);
        assert_eq!(u32::from_le_bytes(encoded[12..16].try_into().unwrap()), 800);
        assert_eq!(u32::from_le_bytes(encoded[16..20].try_into().unwrap()), 688);
        assert_eq!(
            u32::from_le_bytes(encoded[20..24].try_into().unwrap()),
            1_520
        );
        assert_eq!(&encoded[32..40], b"ASPLIVE1");
        assert_eq!(&encoded[832..836], b"ASJA");
        assert_eq!(
            decode_pool_v1_pair_late_public_statement_v1(&encoded),
            Ok(statement)
        );
        assert_eq!(
            merged_c1_transcript(&encoded),
            [
                0x79, 0x1c, 0x2c, 0x21, 0x1e, 0x9d, 0x84, 0x07, 0x39, 0x24, 0x95, 0xbc, 0xf1, 0x56,
                0xc3, 0xad, 0x4b, 0x73, 0x32, 0x84, 0x49, 0xd2, 0xbb, 0xbe, 0x2a, 0xb4, 0x37, 0x04,
                0xfc, 0x1b, 0x45, 0x66,
            ],
        );
    }

    #[test]
    fn late_public_statement_single_byte_mutations_are_rejected_or_rebound() {
        let mut encoded = [0u8; POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES];
        encode_pool_v1_pair_late_public_statement_v1(&late_statement(), &mut encoded).unwrap();
        let baseline = merged_c1_transcript(&encoded);

        let mut header = encoded;
        header[0] ^= 1;
        assert_eq!(
            decode_pool_v1_pair_late_public_statement_v1(&header),
            Err(PoolV1PairLatePublicStatementErrorV1::WrongMagic)
        );

        let mut old_snapshot = encoded;
        old_snapshot[32 + 48] ^= 1;
        assert!(decode_pool_v1_pair_late_public_statement_v1(&old_snapshot).is_ok());
        assert_ne!(merged_c1_transcript(&old_snapshot), baseline);

        let mut afterstate = encoded;
        afterstate[832 + 16] ^= 1;
        assert!(decode_pool_v1_pair_late_public_statement_v1(&afterstate).is_ok());
        assert_ne!(merged_c1_transcript(&afterstate), baseline);

        let mut afterstate_envelope = encoded;
        afterstate_envelope[832] ^= 1;
        assert!(matches!(
            decode_pool_v1_pair_late_public_statement_v1(&afterstate_envelope),
            Err(PoolV1PairLatePublicStatementErrorV1::Afterstate(_))
        ));
    }
}

/// Differential oracle for the translatability rewrite of the frontier read:
/// the pre-rewrite text of `decode_pool_v1_pair_live_snapshot_v1`, kept
/// verbatim and compared with the shipped form in both directions.
#[cfg(test)]
mod translatability_oracle {
    use super::*;
    use aspis_core::field::{M31, P};

    fn decode_pool_v1_pair_live_snapshot_v1_old(
        bytes: &[u8],
    ) -> Result<PoolV1PairLiveSnapshotV1, PoolV1PairLiveSnapshotErrorV1> {
        if bytes.len() != POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES {
            return Err(PoolV1PairLiveSnapshotErrorV1::WrongLength);
        }
        if bytes[..8] != POOL_V1_PAIR_LIVE_SNAPSHOT_MAGIC[0..8] {
            return Err(PoolV1PairLiveSnapshotErrorV1::WrongMagic);
        }
        if bytes[8] != POOL_V1_PAIR_LIVE_SNAPSHOT_VERSION {
            return Err(PoolV1PairLiveSnapshotErrorV1::WrongVersion);
        }
        if bytes[9] != 0
            || bytes[10] != 0
            || bytes[11] != 0
            || bytes[12] != 0
            || bytes[13] != 0
            || bytes[14] != 0
            || bytes[15] != 0
        {
            return Err(PoolV1PairLiveSnapshotErrorV1::NonZeroReserved);
        }
        if bytes[16..48] != POOL_V1_PAIR_TREE_FORMAT_BINDING[0..32] {
            return Err(PoolV1PairLiveSnapshotErrorV1::WrongFormatBinding);
        }
        let current_root = decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
            bytes[128..160].try_into(),
        ))
        .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?;
        let frontier = [
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[160..192].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[192..224].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[224..256].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[256..288].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[288..320].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[320..352].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[352..384].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[384..416].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[416..448].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[448..480].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[480..512].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[512..544].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[544..576].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[576..608].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[608..640].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[640..672].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[672..704].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[704..736].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[736..768].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
            decode_digest_canonical(crate::atomic_statement::unwrap_fixed_slice(
                bytes[768..800].try_into(),
            ))
            .map_err(|_| PoolV1PairLiveSnapshotErrorV1::NonCanonicalDigest)?,
        ];
        let snapshot = PoolV1PairLiveSnapshotV1 {
            pool: crate::atomic_statement::unwrap_fixed_slice(bytes[48..80].try_into()),
            deployment_domain: crate::atomic_statement::unwrap_fixed_slice(bytes[80..112].try_into()),
            sequence: u64::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
                bytes[112..120].try_into(),
            )),
            next_pair_index: u64::from_le_bytes(crate::atomic_statement::unwrap_fixed_slice(
                bytes[120..128].try_into(),
            )),
            current_root,
            frontier,
        };
        validate_pool_v1_pair_live_snapshot_v1(&snapshot)?;
        Ok(snapshot)
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn byte(&mut self) -> u8 {
            self.next() as u8
        }
        /// A digest word: canonical, the boundary values, or arbitrary.
        fn word(&mut self) -> u32 {
            match self.next() % 5 {
                0 => P - 1,
                1 => P,
                2 => u32::MAX,
                3 => self.next() as u32,
                _ => (self.next() % u64::from(P)) as u32,
            }
        }
        fn digest(&mut self) -> Digest {
            core::array::from_fn(|_| M31((self.next() % u64::from(P)) as u32))
        }
    }

    fn valid(rng: &mut Rng) -> PoolV1PairLiveSnapshotV1 {
        let index = rng.next() % POOL_V1_PAIR_CAPACITY;
        PoolV1PairLiveSnapshotV1 {
            pool: [rng.byte() | 1; 32],
            deployment_domain: [rng.byte() | 1; 32],
            sequence: index,
            next_pair_index: index,
            current_root: rng.digest(),
            frontier: core::array::from_fn(|_| rng.digest()),
        }
    }

    fn encode(value: &PoolV1PairLiveSnapshotV1) -> [u8; POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES] {
        let mut image = [0u8; POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES];
        encode_pool_v1_pair_live_snapshot_v1(value, &mut image).unwrap();
        image
    }

    fn compare(bytes: &[u8]) -> bool {
        let new = decode_pool_v1_pair_live_snapshot_v1(bytes);
        assert_eq!(new, decode_pool_v1_pair_live_snapshot_v1_old(bytes), "{bytes:?}");
        if let Ok(value) = new {
            assert_eq!(encode(&value).as_ref(), bytes);
        }
        new.is_ok()
    }

    #[test]
    fn live_snapshot_decoder_equals_the_old_text_on_every_single_byte_corruption() {
        let mut rng = Rng(0x5a95_0000_0000_0001);
        let mut cases = 0usize;
        for _ in 0..3 {
            let value = valid(&mut rng);
            let image = encode(&value);
            assert_eq!(decode_pool_v1_pair_live_snapshot_v1(&image), Ok(value));
            for position in 0..image.len() {
                for byte in 0..=255u8 {
                    let mut corrupted = image;
                    corrupted[position] = byte;
                    compare(&corrupted);
                    cases += 1;
                }
            }
            let mut long = image.to_vec();
            long.extend_from_slice(&[0u8; 8]);
            for length in 0..long.len() {
                compare(&long[..length]);
                cases += 1;
            }
        }
        assert!(cases > 600_000, "{cases}");
    }

    #[test]
    fn live_snapshot_decoder_equals_the_old_text_on_random_images() {
        let mut rng = Rng(0x5a95_0000_0000_0002);
        let mut accepted = 0usize;
        for case in 0..150_000usize {
            let value = valid(&mut rng);
            let mut image = encode(&value);
            for _ in 0..(rng.next() % 4) {
                let word = (rng.next() % 168) as usize;
                let start = 128 + 4 * word;
                image[start..start + 4].copy_from_slice(&rng.word().to_le_bytes());
            }
            if case % 13 == 0 {
                image[112 + 8 * (rng.next() % 2) as usize] ^= 1;
            }
            if case % 17 == 0 {
                image[(rng.next() % 16) as usize] = rng.byte();
            }
            accepted += usize::from(compare(&image));
        }
        assert!(accepted > 10_000, "{accepted}");
    }
}

/// Differential test of `PoolV1PairLeafWitnessV1::validate` against its frozen body (commit 3d700effcabe,
/// pair_tree_profile.rs 124-158). The frozen body is kept verbatim; adapted only by its name and by taking the
/// witness as the parameter `this` in place of `&self` (a free function in place of a method).
#[cfg(test)]
mod differential_pair_leaf_witness_validate {
    extern crate std;
    use super::*;

    fn frozen_validate(this: &PoolV1PairLeafWitnessV1) -> Result<(), PoolV1PairLeafErrorV1> {
        if !digest_is_canonical(&this.first_commitment)
            || !digest_is_canonical(&this.second_commitment)
        {
            return Err(PoolV1PairLeafErrorV1::NonCanonicalCommitment);
        }
        if this.second_occupied.0 >= P {
            return Err(PoolV1PairLeafErrorV1::NonCanonicalOccupancy);
        }
        if this.second_occupancy_inverse.0 >= P {
            return Err(PoolV1PairLeafErrorV1::NonCanonicalInverse);
        }

        let one_minus_occupied = M31::ONE.sub(this.second_occupied);
        if this.second_occupied.mul(this.second_occupied.sub(M31::ONE)) != M31::ZERO {
            return Err(PoolV1PairLeafErrorV1::OccupancyNotBoolean);
        }
        if this.second_sentinel().mul(this.second_occupancy_inverse) != this.second_occupied {
            return Err(PoolV1PairLeafErrorV1::SentinelInverseMismatch);
        }
        if one_minus_occupied.mul(this.second_occupancy_inverse) != M31::ZERO {
            return Err(PoolV1PairLeafErrorV1::EmptyInverseNonZero);
        }
        if this
            .second_commitment
            .iter()
            .any(|limb| one_minus_occupied.mul(*limb) != M31::ZERO)
        {
            return Err(PoolV1PairLeafErrorV1::EmptyCommitmentNonZero);
        }
        if this.second_occupied == M31::ONE && this.second_sentinel() == M31::ZERO {
            return Err(PoolV1PairLeafErrorV1::OccupiedSentinelZero);
        }
        Ok(())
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
        /// Any u32: the canonical edges 0, 1, 2, p - 2, p - 1, the non-canonical p, p + 1, 2^31 and u32::MAX, or
        /// uniform below p.
        fn any(&mut self) -> M31 {
            const EDGES: [u32; 9] = [0, 1, 2, P - 2, P - 1, P, P + 1, 1 << 31, u32::MAX];
            M31(if self.next() % 2 == 0 { EDGES[(self.next() % 9) as usize] } else { (self.next() % u64::from(P)) as u32 })
        }
        /// A canonical value: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn canonical(&mut self) -> M31 {
            M31(match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            })
        }
        fn nonzero(&mut self) -> M31 {
            M31(1 + (self.next() % u64::from(P - 1)) as u32)
        }
    }

    /// A witness that passes every check: occupied (sentinel non-zero, inverse its inverse) or empty (all zero).
    fn valid(rng: &mut Rng, occupied: bool) -> PoolV1PairLeafWitnessV1 {
        let first_commitment = core::array::from_fn(|_| rng.canonical());
        if occupied {
            let mut second_commitment: Digest = core::array::from_fn(|_| rng.canonical());
            second_commitment[POOL_V1_PAIR_SECOND_SENTINEL_LANE] = rng.nonzero();
            PoolV1PairLeafWitnessV1 {
                first_commitment,
                second_occupied: M31::ONE,
                second_commitment,
                second_occupancy_inverse: second_commitment[POOL_V1_PAIR_SECOND_SENTINEL_LANE].inv(),
            }
        } else {
            PoolV1PairLeafWitnessV1 {
                first_commitment,
                second_occupied: M31::ZERO,
                second_commitment: [M31::ZERO; 8],
                second_occupancy_inverse: M31::ZERO,
            }
        }
    }

    fn index(result: Result<(), PoolV1PairLeafErrorV1>) -> usize {
        match result {
            Ok(()) => 0,
            Err(PoolV1PairLeafErrorV1::NonCanonicalCommitment) => 1,
            Err(PoolV1PairLeafErrorV1::NonCanonicalOccupancy) => 2,
            Err(PoolV1PairLeafErrorV1::NonCanonicalInverse) => 3,
            Err(PoolV1PairLeafErrorV1::OccupancyNotBoolean) => 4,
            Err(PoolV1PairLeafErrorV1::SentinelInverseMismatch) => 5,
            Err(PoolV1PairLeafErrorV1::EmptyInverseNonZero) => 6,
            Err(PoolV1PairLeafErrorV1::EmptyCommitmentNonZero) => 7,
            Err(PoolV1PairLeafErrorV1::OccupiedSentinelZero) => 8,
            Err(PoolV1PairLeafErrorV1::SelectedSlotEmpty) => 9,
        }
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x1eaf_0000_0000_0005);
        let mut seen = [0usize; 10];
        let mut cases = 0usize;
        let check = |w: &PoolV1PairLeafWitnessV1, seen: &mut [usize; 10]| {
            let new = w.validate();
            assert_eq!(new, frozen_validate(w), "{w:?}");
            seen[index(new)] += 1;
        };
        let edges = [0, 1, 2, P - 2, P - 1, P, P + 1, 1 << 31, u32::MAX].map(M31);
        // From a valid occupied and a valid empty witness: each single field (every commitment limb, the occupancy,
        // the inverse) set to each edge value.
        for _ in 0..20 {
            for occupied in [false, true] {
                let base = valid(&mut rng, occupied);
                check(&base, &mut seen);
                cases += 1;
                for &e in &edges {
                    for limb in 0..8 {
                        let mut w = base;
                        w.first_commitment[limb] = e;
                        check(&w, &mut seen);
                        let mut w = base;
                        w.second_commitment[limb] = e;
                        check(&w, &mut seen);
                        cases += 2;
                    }
                    let mut w = base;
                    w.second_occupied = e;
                    check(&w, &mut seen);
                    let mut w = base;
                    w.second_occupancy_inverse = e;
                    check(&w, &mut seen);
                    cases += 2;
                }
            }
        }
        // Empty witness with one non-zero commitment limb (each lane), with and without a non-zero inverse.
        for limb in 0..8 {
            for inverse in [M31::ZERO, M31::ONE] {
                let mut w = valid(&mut rng, false);
                w.second_commitment[limb] = rng.nonzero();
                w.second_occupancy_inverse = inverse;
                check(&w, &mut seen);
                cases += 1;
            }
        }
        // Random witnesses: structured (occupancy 0 or 1, sentinel and inverse related or not) and unstructured.
        for n in 0..300_000u64 {
            let occupied = rng.next() % 2 == 0;
            let w = match n % 4 {
                0 => PoolV1PairLeafWitnessV1 {
                    first_commitment: core::array::from_fn(|_| rng.any()),
                    second_occupied: rng.any(),
                    second_commitment: core::array::from_fn(|_| rng.any()),
                    second_occupancy_inverse: rng.any(),
                },
                1 => {
                    let mut w = valid(&mut rng, occupied);
                    w.second_commitment[(rng.next() % 8) as usize] = rng.canonical();
                    w
                }
                2 => {
                    let mut w = valid(&mut rng, occupied);
                    w.second_occupied = M31((rng.next() % 2) as u32);
                    w.second_occupancy_inverse = rng.canonical();
                    w
                }
                _ => valid(&mut rng, occupied),
            };
            check(&w, &mut seen);
            cases += 1;
        }
        assert_eq!(cases, 20 * 2 * (1 + 9 * 18) + 16 + 300_000);
        // Every error value of the frozen code is reached except OccupiedSentinelZero (an occupancy of one has
        // already required sentinel * inverse = 1) and SelectedSlotEmpty (not returned by `validate`).
        for k in 0..8 {
            assert!(seen[k] > 100, "{seen:?}");
        }
        std::println!(
            "differential_pair_leaf_witness_validate: {cases} cases; outcomes [Ok, NonCanonicalCommitment, \
             NonCanonicalOccupancy, NonCanonicalInverse, OccupancyNotBoolean, SentinelInverseMismatch, \
             EmptyInverseNonZero, EmptyCommitmentNonZero, OccupiedSentinelZero, SelectedSlotEmpty] = {seen:?}; {} ms",
            start.elapsed().as_millis()
        );
    }
}

#[cfg(test)]
mod shared_prep2_option_eq_tests {
    /// S2-1: the `match` on `checked_add(1)` equals the old comparison `checked_add(1) != Some(next)`,
    /// including overflow (`None` counts as different).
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
