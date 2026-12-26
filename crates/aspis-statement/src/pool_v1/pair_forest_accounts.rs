//! Production-inactive account formats for the eight-lane pair forest.
//!
//! These codecs deliberately do not reinterpret the existing single-tree Pair
//! Pool formats.  The master is the stable per-mint identity and policy
//! namespace; each lane owns an independent pair-tree image; immutable
//! checkpoints bind one coherent vector of eight lane sequences to a supplied
//! global root.  Computing that root remains outside this plumbing module.

use aspis_core::field::P;

use crate::{decode_digest_canonical, encode_digest_canonical, poseidon2::Digest};

use super::{
    decode_pool_identity_v1, decode_verifier_policy_v1, encode_pool_identity_v1,
    encode_verifier_policy_v1, validate_verifier_policy_v1, IncrementalMerkleTreeV1,
    PoolIdentityV1, PoolV1TreeError, VerifierPolicyV1, POOL_V1_DIGEST_ENCODING_VERSION,
    POOL_V1_IDENTITY_BYTES, POOL_V1_PAIR_CAPACITY, POOL_V1_TREE_DEPTH,
    POOL_V1_TREE_STATE_ACCOUNT_BYTES, POOL_V1_VERIFIER_POLICY_BYTES,
};

pub const POOL_V1_PAIR_FOREST_LANE_COUNT: usize = 8;
pub const POOL_V1_PAIR_FOREST_ALL_LANES_MASK: u8 = 0xff;

pub const POOL_V1_PAIR_FOREST_MASTER_MAGIC: [u8; 4] = *b"ASM8";
pub const POOL_V1_PAIR_FOREST_MASTER_VERSION: u8 = 5;
pub const POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES: usize = 384;

pub const POOL_V1_PAIR_FOREST_LANE_MAGIC: [u8; 4] = *b"ASL8";
pub const POOL_V1_PAIR_FOREST_LANE_VERSION: u8 = 4;
pub const POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES: usize = 80;
pub const POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES: usize =
    POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + POOL_V1_TREE_STATE_ACCOUNT_BYTES;

pub const POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC: [u8; 4] = *b"ASC8";
pub const POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION: u8 = 4;
pub const POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES: usize = 192;

/// Account forest binding for the V2-PIN-5 domain-separated pair-leaf relation.
/// The embedded version bytes isolate PIN-5 accounts from PIN-3/PIN-4 forests.
pub const POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING: [u8; 32] = [
    b'A',
    b'S',
    b'P',
    b'I',
    b'S',
    b'F',
    b'O',
    b'R',
    b'E',
    b'S',
    b'T',
    b'8',
    POOL_V1_PAIR_FOREST_MASTER_VERSION,
    POOL_V1_PAIR_FOREST_LANE_VERSION,
    POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION,
    POOL_V1_PAIR_FOREST_LANE_COUNT as u8,
    POOL_V1_DIGEST_ENCODING_VERSION,
    POOL_V1_TREE_DEPTH as u8,
    1, // one pair append advances one lane sequence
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

const MASTER_NEXT_CHECKPOINT_OFFSET: usize = 40;
const MASTER_INITIALIZED_MASK_OFFSET: usize = 48;
const MASTER_HAS_CHECKPOINT_OFFSET: usize = 49;
const MASTER_IDENTITY_OFFSET: usize = 64;
const MASTER_POLICY_OFFSET: usize = MASTER_IDENTITY_OFFSET + POOL_V1_IDENTITY_BYTES;
const MASTER_LAST_SEQUENCES_OFFSET: usize = 320;

const LANE_MASTER_OFFSET: usize = 40;
const LANE_TREE_OFFSET: usize = POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES;

const CHECKPOINT_MASTER_OFFSET: usize = 8;
const CHECKPOINT_DOMAIN_OFFSET: usize = 40;
const CHECKPOINT_SEQUENCE_OFFSET: usize = 72;
const CHECKPOINT_GLOBAL_ROOT_OFFSET: usize = 80;
const CHECKPOINT_LANE_SEQUENCES_OFFSET: usize = 112;

const _: () = assert!(MASTER_POLICY_OFFSET + POOL_V1_VERIFIER_POLICY_BYTES == 312);
const _: () = assert!(POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES == 768);
const _: () = assert!(CHECKPOINT_LANE_SEQUENCES_OFFSET + 8 * 8 == 176);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolV1PairForestAccountErrorV1 {
    WrongLength,
    WrongMagic,
    WrongVersion,
    WrongLaneCount,
    WrongDigestEncoding,
    WrongDepth,
    WrongFormatBinding,
    NonZeroReserved,
    ZeroRequiredBinding,
    InvalidBoolean,
    InvalidMasterState,
    InvalidLane,
    LaneMasterMismatch,
    LaneOrderMismatch,
    LaneSequenceDecreased,
    DuplicateCheckpoint,
    CheckpointSequenceOverflow,
    NonCanonicalDigest,
    Identity,
    Policy,
    Tree(PoolV1TreeError),
}

impl From<PoolV1TreeError> for PoolV1PairForestAccountErrorV1 {
    fn from(error: PoolV1TreeError) -> Self {
        Self::Tree(error)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestMasterV1 {
    /// Canonical PDA bump persisted by Pool initialization (wire byte 7).
    pub bump: u8,
    /// AS2I stores the canonical SPL signing bump at offset 50 (zero for SOL).
    pub vault_authority_bump: u8,
    pub identity: PoolIdentityV1,
    pub verifier_policy: VerifierPolicyV1,
    pub initialized_lane_mask: u8,
    pub has_checkpoint: bool,
    /// Sequence assigned to the next immutable checkpoint account.
    pub next_checkpoint_sequence: u64,
    pub last_checkpoint_lane_sequences: [u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestLaneStateV1 {
    /// Canonical PDA bump persisted by Pool initialization (wire byte 72).
    pub bump: u8,
    pub master: [u8; 32],
    pub lane_id: u8,
    pub tree: IncrementalMerkleTreeV1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestCheckpointV1 {
    /// Canonical PDA bump supplied by the account planner (wire byte 7).
    pub bump: u8,
    pub master: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub checkpoint_sequence: u64,
    pub global_root: Digest,
    pub lane_sequences: [u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolV1PairForestCheckpointPlanV1 {
    pub next_master: PoolV1PairForestMasterV1,
    pub checkpoint: PoolV1PairForestCheckpointV1,
}

#[inline]
fn digest_is_canonical(digest: &Digest) -> bool {
    let mut i = 0;
    while i < digest.len() {
        if digest[i].0 >= P {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
fn first_canonical_byte(digest: &Digest) -> u8 {
    encode_digest_canonical(digest)[0]
}

/// Canonical output lane for both outputs of a private spend.
#[inline]
pub fn pool_v1_pair_forest_output_lane_v1(
    nullifier: &Digest,
) -> Result<u8, PoolV1PairForestAccountErrorV1> {
    if !digest_is_canonical(nullifier) {
        return Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest);
    }
    Ok(first_canonical_byte(nullifier) & 7)
}

/// Canonical lane for a public deposit commitment.
#[inline]
pub fn pool_v1_pair_forest_deposit_lane_v1(
    commitment: &Digest,
) -> Result<u8, PoolV1PairForestAccountErrorV1> {
    if !digest_is_canonical(commitment) {
        return Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest);
    }
    Ok(first_canonical_byte(commitment) & 7)
}

fn validate_master(
    master: &PoolV1PairForestMasterV1,
) -> Result<(), PoolV1PairForestAccountErrorV1> {
    if master.identity.pool == [0u8; 32]
        || master.identity.asset_mint == [0u8; 32]
        || master.identity.token_program == [0u8; 32]
        || master.identity.deployment_domain == [0u8; 32]
    {
        return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
    }
    validate_verifier_policy_v1(&master.verifier_policy)
        .map_err(|_| PoolV1PairForestAccountErrorV1::Policy)?;
    if any_lane_sequence_above_capacity(&master.last_checkpoint_lane_sequences) {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    if (!master.has_checkpoint
        && (master.next_checkpoint_sequence != 0
            || master.last_checkpoint_lane_sequences != [0u64; 8]))
        || (master.has_checkpoint && master.next_checkpoint_sequence == 0)
    {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    Ok(())
}

pub fn encode_pool_v1_pair_forest_master_v1(
    master: &PoolV1PairForestMasterV1,
) -> Result<[u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES], PoolV1PairForestAccountErrorV1> {
    validate_master(master)?;
    let mut output = [0u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES];
    output[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_MASTER_MAGIC);
    output[4] = POOL_V1_PAIR_FOREST_MASTER_VERSION;
    output[5] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
    output[6] = POOL_V1_DIGEST_ENCODING_VERSION;
    output[7] = master.bump;
    output[50] = master.vault_authority_bump;
    output[8..40].copy_from_slice(&POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING);
    output[MASTER_NEXT_CHECKPOINT_OFFSET..MASTER_INITIALIZED_MASK_OFFSET]
        .copy_from_slice(&master.next_checkpoint_sequence.to_le_bytes());
    output[MASTER_INITIALIZED_MASK_OFFSET] = master.initialized_lane_mask;
    output[MASTER_HAS_CHECKPOINT_OFFSET] = u8::from(master.has_checkpoint);
    output[MASTER_IDENTITY_OFFSET..MASTER_POLICY_OFFSET]
        .copy_from_slice(&encode_pool_identity_v1(&master.identity));
    output[MASTER_POLICY_OFFSET..312].copy_from_slice(
        &encode_verifier_policy_v1(&master.verifier_policy)
            .map_err(|_| PoolV1PairForestAccountErrorV1::Policy)?,
    );
    for (lane, sequence) in master.last_checkpoint_lane_sequences.iter().enumerate() {
        let start = MASTER_LAST_SEQUENCES_OFFSET + 8 * lane;
        output[start..start + 8].copy_from_slice(&sequence.to_le_bytes());
    }
    Ok(output)
}

pub fn decode_pool_v1_pair_forest_master_v1(
    bytes: &[u8],
) -> Result<PoolV1PairForestMasterV1, PoolV1PairForestAccountErrorV1> {
    if bytes.len() != POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES {
        return Err(PoolV1PairForestAccountErrorV1::WrongLength);
    }
    if bytes[..4] != POOL_V1_PAIR_FOREST_MASTER_MAGIC[..] {
        return Err(PoolV1PairForestAccountErrorV1::WrongMagic);
    }
    if bytes[4] != POOL_V1_PAIR_FOREST_MASTER_VERSION {
        return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
    }
    if bytes[5] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8 {
        return Err(PoolV1PairForestAccountErrorV1::WrongLaneCount);
    }
    if bytes[6] != POOL_V1_DIGEST_ENCODING_VERSION {
        return Err(PoolV1PairForestAccountErrorV1::WrongDigestEncoding);
    }
    if any_nonzero_byte(&bytes[51..64]) || bytes[312..320] != [0u8; 8][..] {
        return Err(PoolV1PairForestAccountErrorV1::NonZeroReserved);
    }
    if bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING[..] {
        return Err(PoolV1PairForestAccountErrorV1::WrongFormatBinding);
    }
    let has_checkpoint = match bytes[MASTER_HAS_CHECKPOINT_OFFSET] {
        0 => false,
        1 => true,
        _ => return Err(PoolV1PairForestAccountErrorV1::InvalidBoolean),
    };
    let identity = decode_pool_identity_v1(&bytes[MASTER_IDENTITY_OFFSET..MASTER_POLICY_OFFSET])
        .map_err(|_| PoolV1PairForestAccountErrorV1::Identity)?;
    let verifier_policy = decode_verifier_policy_v1(&bytes[MASTER_POLICY_OFFSET..312])
        .map_err(|_| PoolV1PairForestAccountErrorV1::Policy)?;
    let last_checkpoint_lane_sequences = lane_sequences_at(bytes, MASTER_LAST_SEQUENCES_OFFSET);
    let master = PoolV1PairForestMasterV1 {
        bump: bytes[7],
        vault_authority_bump: bytes[50],
        identity,
        verifier_policy,
        initialized_lane_mask: bytes[MASTER_INITIALIZED_MASK_OFFSET],
        has_checkpoint,
        next_checkpoint_sequence: u64::from_le_bytes(
            bytes[MASTER_NEXT_CHECKPOINT_OFFSET..MASTER_INITIALIZED_MASK_OFFSET]
                .try_into()
                .unwrap(),
        ),
        last_checkpoint_lane_sequences,
    };
    validate_master(&master)?;
    Ok(master)
}

pub fn encode_pool_v1_pair_forest_lane_state_v1(
    lane: &PoolV1PairForestLaneStateV1,
    pair_empty_roots: &[Digest; POOL_V1_TREE_DEPTH + 1],
) -> Result<[u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES], PoolV1PairForestAccountErrorV1> {
    if usize::from(lane.lane_id) >= POOL_V1_PAIR_FOREST_LANE_COUNT {
        return Err(PoolV1PairForestAccountErrorV1::InvalidLane);
    }
    if lane.master == [0u8; 32] {
        return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
    }
    if lane.tree.next_leaf_index > POOL_V1_PAIR_CAPACITY {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    let tree = lane.tree.encode_with_empty_roots(pair_empty_roots)?;
    let mut output = [0u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES];
    output[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_LANE_MAGIC);
    output[4] = POOL_V1_PAIR_FOREST_LANE_VERSION;
    output[5] = lane.lane_id;
    output[6] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
    output[7] = POOL_V1_TREE_DEPTH as u8;
    output[8..40].copy_from_slice(&POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING);
    output[LANE_MASTER_OFFSET..72].copy_from_slice(&lane.master);
    output[72] = lane.bump;
    output[LANE_TREE_OFFSET..].copy_from_slice(&tree);
    Ok(output)
}

pub fn decode_pool_v1_pair_forest_lane_state_v1(
    bytes: &[u8],
    pair_empty_roots: &[Digest; POOL_V1_TREE_DEPTH + 1],
) -> Result<PoolV1PairForestLaneStateV1, PoolV1PairForestAccountErrorV1> {
    if bytes.len() != POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES {
        return Err(PoolV1PairForestAccountErrorV1::WrongLength);
    }
    if bytes[..4] != POOL_V1_PAIR_FOREST_LANE_MAGIC[..] {
        return Err(PoolV1PairForestAccountErrorV1::WrongMagic);
    }
    if bytes[4] != POOL_V1_PAIR_FOREST_LANE_VERSION {
        return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
    }
    if usize::from(bytes[5]) >= POOL_V1_PAIR_FOREST_LANE_COUNT {
        return Err(PoolV1PairForestAccountErrorV1::InvalidLane);
    }
    if bytes[6] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8 {
        return Err(PoolV1PairForestAccountErrorV1::WrongLaneCount);
    }
    if bytes[7] != POOL_V1_TREE_DEPTH as u8 {
        return Err(PoolV1PairForestAccountErrorV1::WrongDepth);
    }
    if bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING[..] {
        return Err(PoolV1PairForestAccountErrorV1::WrongFormatBinding);
    }
    let master: [u8; 32] = bytes[LANE_MASTER_OFFSET..72].try_into().unwrap();
    if master == [0u8; 32] {
        return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
    }
    // The crate's `any_nonzero_byte` instead of `iter().any` (same result).
    if any_nonzero_byte(&bytes[73..LANE_TREE_OFFSET]) {
        return Err(PoolV1PairForestAccountErrorV1::NonZeroReserved);
    }
    let tree = IncrementalMerkleTreeV1::decode_with_empty_roots(
        &bytes[LANE_TREE_OFFSET..],
        pair_empty_roots,
    )?;
    if tree.next_leaf_index > POOL_V1_PAIR_CAPACITY {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    Ok(PoolV1PairForestLaneStateV1 {
        bump: bytes[72],
        master,
        lane_id: bytes[5],
        tree,
    })
}

pub fn encode_pool_v1_pair_forest_checkpoint_v1(
    checkpoint: &PoolV1PairForestCheckpointV1,
) -> Result<[u8; POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES], PoolV1PairForestAccountErrorV1> {
    if checkpoint.master == [0u8; 32] || checkpoint.deployment_domain == [0u8; 32] {
        return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
    }
    if !digest_is_canonical(&checkpoint.global_root) {
        return Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest);
    }
    // Translatable form (the tools reject: "could not match the contexts"): the crate's `any_lane_sequence_above_capacity`
    // instead of `iter().any`, and an index loop instead of `iter().enumerate()` for the copy (same bytes).
    if any_lane_sequence_above_capacity(&checkpoint.lane_sequences) {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    let mut output = [0u8; POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES];
    output[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC);
    output[4] = POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION;
    output[5] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
    output[6] = POOL_V1_DIGEST_ENCODING_VERSION;
    output[7] = checkpoint.bump;
    output[CHECKPOINT_MASTER_OFFSET..CHECKPOINT_DOMAIN_OFFSET].copy_from_slice(&checkpoint.master);
    output[CHECKPOINT_DOMAIN_OFFSET..CHECKPOINT_SEQUENCE_OFFSET]
        .copy_from_slice(&checkpoint.deployment_domain);
    output[CHECKPOINT_SEQUENCE_OFFSET..CHECKPOINT_GLOBAL_ROOT_OFFSET]
        .copy_from_slice(&checkpoint.checkpoint_sequence.to_le_bytes());
    output[CHECKPOINT_GLOBAL_ROOT_OFFSET..CHECKPOINT_LANE_SEQUENCES_OFFSET]
        .copy_from_slice(&encode_digest_canonical(&checkpoint.global_root));
    let mut lane = 0;
    while lane < POOL_V1_PAIR_FOREST_LANE_COUNT {
        let start = CHECKPOINT_LANE_SEQUENCES_OFFSET + 8 * lane;
        output[start..start + 8].copy_from_slice(&checkpoint.lane_sequences[lane].to_le_bytes());
        lane += 1;
    }
    Ok(output)
}

pub fn decode_pool_v1_pair_forest_checkpoint_v1(
    bytes: &[u8],
) -> Result<PoolV1PairForestCheckpointV1, PoolV1PairForestAccountErrorV1> {
    if bytes.len() != POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES {
        return Err(PoolV1PairForestAccountErrorV1::WrongLength);
    }
    if bytes[..4] != POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC[..] {
        return Err(PoolV1PairForestAccountErrorV1::WrongMagic);
    }
    if bytes[4] != POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION {
        return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
    }
    if bytes[5] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8 {
        return Err(PoolV1PairForestAccountErrorV1::WrongLaneCount);
    }
    if bytes[6] != POOL_V1_DIGEST_ENCODING_VERSION {
        return Err(PoolV1PairForestAccountErrorV1::WrongDigestEncoding);
    }
    if any_nonzero_byte(&bytes[176..]) {
        return Err(PoolV1PairForestAccountErrorV1::NonZeroReserved);
    }
    let master: [u8; 32] = bytes[CHECKPOINT_MASTER_OFFSET..CHECKPOINT_DOMAIN_OFFSET]
        .try_into()
        .unwrap();
    let deployment_domain: [u8; 32] = bytes[CHECKPOINT_DOMAIN_OFFSET..CHECKPOINT_SEQUENCE_OFFSET]
        .try_into()
        .unwrap();
    if master == [0u8; 32] || deployment_domain == [0u8; 32] {
        return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
    }
    let global_root = decode_digest_canonical(
        bytes[CHECKPOINT_GLOBAL_ROOT_OFFSET..CHECKPOINT_LANE_SEQUENCES_OFFSET]
            .try_into()
            .unwrap(),
    )
    .map_err(|_| PoolV1PairForestAccountErrorV1::NonCanonicalDigest)?;
    let lane_sequences = lane_sequences_at(bytes, CHECKPOINT_LANE_SEQUENCES_OFFSET);
    if any_lane_sequence_above_capacity(&lane_sequences) {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    Ok(PoolV1PairForestCheckpointV1 {
        bump: bytes[7],
        master,
        deployment_domain,
        checkpoint_sequence: u64::from_le_bytes(
            bytes[CHECKPOINT_SEQUENCE_OFFSET..CHECKPOINT_GLOBAL_ROOT_OFFSET]
                .try_into()
                .unwrap(),
        ),
        global_root,
        lane_sequences,
    })
}

/// The frozen per-lane checks of `plan_pool_v1_pair_forest_checkpoint_v1`, in their order.
fn checkpoint_lane_sequence_v1(
    lane: &PoolV1PairForestLaneStateV1,
    expected_lane: usize,
    pool: &[u8; 32],
) -> Result<u64, PoolV1PairForestAccountErrorV1> {
    if lane.master != *pool {
        return Err(PoolV1PairForestAccountErrorV1::LaneMasterMismatch);
    }
    if usize::from(lane.lane_id) != expected_lane {
        return Err(PoolV1PairForestAccountErrorV1::LaneOrderMismatch);
    }
    if lane.tree.next_leaf_index > POOL_V1_PAIR_CAPACITY {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    Ok(lane.tree.next_leaf_index)
}

/// The frozen progress loop over plain arrays. 1: a lane decreased (the first such lane stops the scan, as the
/// frozen early return did); 2: no lane progressed; 0: otherwise.
fn checkpoint_lane_progress_v1(
    sequences: &[u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
    last: &[u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
) -> u8 {
    let mut decreased = false;
    let mut progressed = false;
    let mut lane = 0;
    while !decreased && lane < POOL_V1_PAIR_FOREST_LANE_COUNT {
        // Branches, not stored comparisons: the emitter stored `a < b` as a Prop in the loop state (run X2c-pool-c8).
        if sequences[lane] < last[lane] {
            decreased = true;
        } else if sequences[lane] > last[lane] {
            progressed = true;
        }
        lane += 1;
    }
    if decreased {
        1
    } else if progressed {
        0
    } else {
        2
    }
}

/// Validate a coherent fixed-order snapshot and prepare one immutable record.
/// The caller supplies the global root computed by the separately reviewed
/// forest combiner and the canonical checkpoint bump from PDA authentication;
/// this function owns only account/state chronology and preserves that bump.
pub fn plan_pool_v1_pair_forest_checkpoint_v1(
    master: &PoolV1PairForestMasterV1,
    lanes: &[PoolV1PairForestLaneStateV1; POOL_V1_PAIR_FOREST_LANE_COUNT],
    global_root: Digest,
    checkpoint_bump: u8,
) -> Result<PoolV1PairForestCheckpointPlanV1, PoolV1PairForestAccountErrorV1> {
    validate_master(master)?;
    if master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK {
        return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
    }
    if !digest_is_canonical(&global_root) {
        return Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest);
    }
    // Translatable form (the tools reject: returns inside loops; a flag loop over the borrowed lanes did not translate either, run
    // X2c-pool-c5 "could not match the contexts"): the per-lane checks in `checkpoint_lane_sequence_v1`, called for
    // lanes 0 to 7 written out (same first failing lane, same error); the progress scan in
    // `checkpoint_lane_progress_v1` over the two plain arrays. `ok_or(..)?` (class 9) as an explicit match.
    const _: () = assert!(POOL_V1_PAIR_FOREST_LANE_COUNT == 8);
    let sequence_0 = match checkpoint_lane_sequence_v1(&lanes[0], 0, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let sequence_1 = match checkpoint_lane_sequence_v1(&lanes[1], 1, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let sequence_2 = match checkpoint_lane_sequence_v1(&lanes[2], 2, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let sequence_3 = match checkpoint_lane_sequence_v1(&lanes[3], 3, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let sequence_4 = match checkpoint_lane_sequence_v1(&lanes[4], 4, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let sequence_5 = match checkpoint_lane_sequence_v1(&lanes[5], 5, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let sequence_6 = match checkpoint_lane_sequence_v1(&lanes[6], 6, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let sequence_7 = match checkpoint_lane_sequence_v1(&lanes[7], 7, &master.identity.pool) {
        Ok(sequence) => sequence,
        Err(err) => return Err(err),
    };
    let lane_sequences = [
        sequence_0, sequence_1, sequence_2, sequence_3, sequence_4, sequence_5, sequence_6, sequence_7,
    ];
    if master.has_checkpoint {
        let progress = checkpoint_lane_progress_v1(&lane_sequences, &master.last_checkpoint_lane_sequences);
        if progress == 1 {
            return Err(PoolV1PairForestAccountErrorV1::LaneSequenceDecreased);
        }
        if progress == 2 {
            return Err(PoolV1PairForestAccountErrorV1::DuplicateCheckpoint);
        }
    }
    let next_sequence = match master.next_checkpoint_sequence.checked_add(1) {
        Some(value) => value,
        None => return Err(PoolV1PairForestAccountErrorV1::CheckpointSequenceOverflow),
    };
    let checkpoint = PoolV1PairForestCheckpointV1 {
        bump: checkpoint_bump,
        master: master.identity.pool,
        deployment_domain: master.identity.deployment_domain,
        checkpoint_sequence: master.next_checkpoint_sequence,
        global_root,
        lane_sequences,
    };
    let next_master = PoolV1PairForestMasterV1 {
        has_checkpoint: true,
        next_checkpoint_sequence: next_sequence,
        last_checkpoint_lane_sequences: lane_sequences,
        ..*master
    };
    validate_master(&next_master)?;
    Ok(PoolV1PairForestCheckpointPlanV1 {
        next_master,
        checkpoint,
    })
}

/// Translator-shaped helpers (Aspis translatability pass): one index loop
/// each, a straight-line body and nothing after the loop but the result.
/// They replace slice iterators (`iter().any`, `iter_mut().enumerate()`)
/// with the same reads in the same order.
#[inline(always)]
fn any_nonzero_byte(bytes: &[u8]) -> bool {
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] != 0 {
            return true;
        }
        index += 1;
    }
    false
}

#[inline(always)]
fn any_lane_sequence_above_capacity(
    sequences: &[u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
) -> bool {
    let mut lane = 0;
    while lane < POOL_V1_PAIR_FOREST_LANE_COUNT {
        if sequences[lane] > POOL_V1_PAIR_CAPACITY {
            return true;
        }
        lane += 1;
    }
    false
}

/// The eight little-endian lane sequences starting at `offset`. Callers have
/// checked the account length, so every read is in bounds.
#[inline(always)]
fn lane_sequences_at(bytes: &[u8], offset: usize) -> [u64; POOL_V1_PAIR_FOREST_LANE_COUNT] {
    let mut sequences = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
    let mut lane = 0;
    while lane < POOL_V1_PAIR_FOREST_LANE_COUNT {
        let start = offset + 8 * lane;
        sequences[lane] = u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap());
        lane += 1;
    }
    sequences
}

#[cfg(test)]
mod tests {
    use aspis_core::field::M31;

    use super::*;
    use crate::pool_v1::{pool_v1_empty_roots, pool_v1_tree_parent, POOL_V1_PAIR_TREE_DEPTH};

    fn digest(seed: u32) -> Digest {
        core::array::from_fn(|index| M31(seed + 17 * index as u32))
    }

    fn pair_empty_roots() -> [Digest; POOL_V1_TREE_DEPTH + 1] {
        let ordinary = pool_v1_empty_roots();
        core::array::from_fn(|level| {
            if level < POOL_V1_TREE_DEPTH {
                ordinary[level + 1]
            } else {
                pool_v1_tree_parent(&ordinary[POOL_V1_TREE_DEPTH], &ordinary[POOL_V1_TREE_DEPTH])
            }
        })
    }

    fn master() -> PoolV1PairForestMasterV1 {
        PoolV1PairForestMasterV1 {
            bump: 251,
            vault_authority_bump: 0,
            identity: PoolIdentityV1 {
                pool: [1u8; 32],
                asset_mint: [2u8; 32],
                token_program: [3u8; 32],
                asset_id: M31(4),
                deployment_domain: [5u8; 32],
            },
            verifier_policy: VerifierPolicyV1 {
                flags: 1,
                registry_program: [6u8; 32],
                registry_authority: [0u8; 32],
                policy_binding: [7u8; 32],
            },
            initialized_lane_mask: POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
            has_checkpoint: false,
            next_checkpoint_sequence: 0,
            last_checkpoint_lane_sequences: [0u64; 8],
        }
    }

    fn lanes(master: [u8; 32]) -> [PoolV1PairForestLaneStateV1; 8] {
        let empty = pair_empty_roots();
        core::array::from_fn(|lane| PoolV1PairForestLaneStateV1 {
            bump: 250 - lane as u8,
            master,
            lane_id: lane as u8,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index: 0,
                root: empty[POOL_V1_PAIR_TREE_DEPTH],
                frontier: core::array::from_fn(|level| empty[level]),
            },
        })
    }

    #[test]
    fn canonical_byte_routes_cover_all_eight_lanes() {
        for expected in 0..8u32 {
            let value = [M31(expected); 8];
            assert_eq!(
                pool_v1_pair_forest_output_lane_v1(&value),
                Ok(expected as u8)
            );
            assert_eq!(
                pool_v1_pair_forest_deposit_lane_v1(&value),
                Ok(expected as u8)
            );
            assert_eq!(encode_digest_canonical(&value)[0] & 7, expected as u8);
        }
        let noncanonical = [M31(P); 8];
        assert_eq!(
            pool_v1_pair_forest_output_lane_v1(&noncanonical),
            Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest)
        );
        assert_eq!(
            pool_v1_pair_forest_deposit_lane_v1(&noncanonical),
            Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest)
        );
    }

    #[test]
    fn master_lane_and_checkpoint_codecs_are_exact_and_version_separated() {
        let master = master();
        let master_image = encode_pool_v1_pair_forest_master_v1(&master).unwrap();
        assert_eq!(
            decode_pool_v1_pair_forest_master_v1(&master_image),
            Ok(master)
        );
        assert_eq!(master_image.len(), 384);

        let empty = pair_empty_roots();
        for lane in lanes(master.identity.pool) {
            let image = encode_pool_v1_pair_forest_lane_state_v1(&lane, &empty).unwrap();
            assert_eq!(
                decode_pool_v1_pair_forest_lane_state_v1(&image, &empty),
                Ok(lane)
            );
            assert_eq!(image.len(), 768);
        }

        let plan = plan_pool_v1_pair_forest_checkpoint_v1(
            &master,
            &lanes(master.identity.pool),
            digest(100),
            249,
        )
        .unwrap();
        let checkpoint_image = encode_pool_v1_pair_forest_checkpoint_v1(&plan.checkpoint).unwrap();
        assert_eq!(
            decode_pool_v1_pair_forest_checkpoint_v1(&checkpoint_image),
            Ok(plan.checkpoint)
        );
        assert_eq!(checkpoint_image.len(), 192);

        let mut old_single_tree = master_image;
        old_single_tree[..4].copy_from_slice(b"ASPJ");
        assert_eq!(
            decode_pool_v1_pair_forest_master_v1(&old_single_tree),
            Err(PoolV1PairForestAccountErrorV1::WrongMagic)
        );
    }

    #[test]
    fn checkpoint_chronology_rejects_duplicate_decrease_and_wrong_lane_order() {
        let master = master();
        let mut lanes = lanes(master.identity.pool);
        let first =
            plan_pool_v1_pair_forest_checkpoint_v1(&master, &lanes, digest(100), 249).unwrap();
        assert_eq!(first.checkpoint.checkpoint_sequence, 0);
        assert_eq!(first.next_master.next_checkpoint_sequence, 1);
        assert_eq!(
            plan_pool_v1_pair_forest_checkpoint_v1(&first.next_master, &lanes, digest(101), 249),
            Err(PoolV1PairForestAccountErrorV1::DuplicateCheckpoint)
        );

        let empty = pair_empty_roots();
        lanes[3].tree = lanes[3]
            .tree
            .append_one_with_empty_roots(digest(500), &empty)
            .unwrap()
            .0;
        let second =
            plan_pool_v1_pair_forest_checkpoint_v1(&first.next_master, &lanes, digest(102), 249)
                .unwrap();
        assert_eq!(second.checkpoint.lane_sequences[3], 1);

        let mut decreased_master = second.next_master;
        decreased_master.last_checkpoint_lane_sequences[2] = 1;
        assert_eq!(
            plan_pool_v1_pair_forest_checkpoint_v1(&decreased_master, &lanes, digest(103), 249),
            Err(PoolV1PairForestAccountErrorV1::LaneSequenceDecreased)
        );

        lanes.swap(0, 1);
        assert_eq!(
            plan_pool_v1_pair_forest_checkpoint_v1(&master, &lanes, digest(104), 249),
            Err(PoolV1PairForestAccountErrorV1::LaneOrderMismatch)
        );
    }

    #[test]
    fn stored_bumps_have_exact_offsets_and_old_formats_fail_closed() {
        let empty = pair_empty_roots();
        for bump in [0, 1, 254, 255] {
            let mut master = master();
            master.bump = bump;
            master.vault_authority_bump = bump;
            let mut lanes = lanes(master.identity.pool);
            lanes[0].bump = bump;
            let plan =
                plan_pool_v1_pair_forest_checkpoint_v1(&master, &lanes, digest(100), bump).unwrap();
            assert_eq!(plan.next_master.bump, bump);
            assert_eq!(plan.checkpoint.bump, bump);
            let mut master_image = encode_pool_v1_pair_forest_master_v1(&plan.next_master).unwrap();
            let mut lane_image =
                encode_pool_v1_pair_forest_lane_state_v1(&lanes[0], &empty).unwrap();
            let mut checkpoint_image =
                encode_pool_v1_pair_forest_checkpoint_v1(&plan.checkpoint).unwrap();
            assert_eq!(master_image[7], bump);
            assert_eq!(master_image[50], bump);
            assert_eq!(lane_image[72], bump);
            assert_eq!(checkpoint_image[7], bump);
            assert_eq!(
                decode_pool_v1_pair_forest_master_v1(&master_image),
                Ok(plan.next_master)
            );
            assert_eq!(
                decode_pool_v1_pair_forest_lane_state_v1(&lane_image, &empty),
                Ok(lanes[0])
            );
            assert_eq!(
                decode_pool_v1_pair_forest_checkpoint_v1(&checkpoint_image),
                Ok(plan.checkpoint)
            );
            assert!(master_image[51..64]
                .iter()
                .chain(&master_image[312..320])
                .all(|b| *b == 0));
            assert_eq!(&lane_image[73..80], &[0; 7]);
            assert_eq!(&checkpoint_image[176..192], &[0; 16]);

            master_image[4] = 1;
            lane_image[4] = 1;
            checkpoint_image[4] = 1;
            assert_eq!(
                decode_pool_v1_pair_forest_master_v1(&master_image),
                Err(PoolV1PairForestAccountErrorV1::WrongVersion)
            );
            assert_eq!(
                decode_pool_v1_pair_forest_lane_state_v1(&lane_image, &empty),
                Err(PoolV1PairForestAccountErrorV1::WrongVersion)
            );
            assert_eq!(
                decode_pool_v1_pair_forest_checkpoint_v1(&checkpoint_image),
                Err(PoolV1PairForestAccountErrorV1::WrongVersion)
            );

            lane_image[4] = POOL_V1_PAIR_FOREST_LANE_VERSION;
            lane_image[73] = 1;
            checkpoint_image[4] = POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION;
            checkpoint_image[176] = 1;
            assert_eq!(
                decode_pool_v1_pair_forest_lane_state_v1(&lane_image, &empty),
                Err(PoolV1PairForestAccountErrorV1::NonZeroReserved)
            );
            assert_eq!(
                decode_pool_v1_pair_forest_checkpoint_v1(&checkpoint_image),
                Err(PoolV1PairForestAccountErrorV1::NonZeroReserved)
            );
        }
    }

    #[test]
    fn reserved_noncanonical_and_incomplete_master_mutations_fail_closed() {
        let master = master();
        let mut master_image = encode_pool_v1_pair_forest_master_v1(&master).unwrap();
        master_image[51] = 1;
        assert_eq!(
            decode_pool_v1_pair_forest_master_v1(&master_image),
            Err(PoolV1PairForestAccountErrorV1::NonZeroReserved)
        );

        let mut incomplete = master;
        incomplete.initialized_lane_mask ^= 1;
        assert_eq!(
            plan_pool_v1_pair_forest_checkpoint_v1(
                &incomplete,
                &lanes(master.identity.pool),
                digest(1),
                249
            ),
            Err(PoolV1PairForestAccountErrorV1::InvalidMasterState)
        );

        let plan = plan_pool_v1_pair_forest_checkpoint_v1(
            &master,
            &lanes(master.identity.pool),
            digest(1),
            249,
        )
        .unwrap();
        let mut image = encode_pool_v1_pair_forest_checkpoint_v1(&plan.checkpoint).unwrap();
        image[80..84].copy_from_slice(&P.to_le_bytes());
        assert_eq!(
            decode_pool_v1_pair_forest_checkpoint_v1(&image),
            Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest)
        );
    }
}

/// Differential oracle for the translatability rewrite: the pre-rewrite text
/// of `validate_master`, `decode_pool_v1_pair_forest_master_v1` and
/// `decode_pool_v1_pair_forest_checkpoint_v1`, kept verbatim and compared with
/// the shipped forms.
#[cfg(test)]
mod translatability_oracle {
    use super::*;

    fn validate_master_old(
        master: &PoolV1PairForestMasterV1,
    ) -> Result<(), PoolV1PairForestAccountErrorV1> {
        if master.identity.pool == [0u8; 32]
            || master.identity.asset_mint == [0u8; 32]
            || master.identity.token_program == [0u8; 32]
            || master.identity.deployment_domain == [0u8; 32]
        {
            return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
        }
        validate_verifier_policy_v1(&master.verifier_policy)
            .map_err(|_| PoolV1PairForestAccountErrorV1::Policy)?;
        if master
            .last_checkpoint_lane_sequences
            .iter()
            .any(|sequence| *sequence > POOL_V1_PAIR_CAPACITY)
        {
            return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
        }
        if (!master.has_checkpoint
            && (master.next_checkpoint_sequence != 0
                || master.last_checkpoint_lane_sequences != [0u64; 8]))
            || (master.has_checkpoint && master.next_checkpoint_sequence == 0)
        {
            return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
        }
        Ok(())
    }

    fn decode_pool_v1_pair_forest_master_v1_old(
        bytes: &[u8],
    ) -> Result<PoolV1PairForestMasterV1, PoolV1PairForestAccountErrorV1> {
        if bytes.len() != POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES {
            return Err(PoolV1PairForestAccountErrorV1::WrongLength);
        }
        if bytes[..4] != POOL_V1_PAIR_FOREST_MASTER_MAGIC {
            return Err(PoolV1PairForestAccountErrorV1::WrongMagic);
        }
        if bytes[4] != POOL_V1_PAIR_FOREST_MASTER_VERSION {
            return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
        }
        if bytes[5] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8 {
            return Err(PoolV1PairForestAccountErrorV1::WrongLaneCount);
        }
        if bytes[6] != POOL_V1_DIGEST_ENCODING_VERSION {
            return Err(PoolV1PairForestAccountErrorV1::WrongDigestEncoding);
        }
        if bytes[51..64].iter().any(|byte| *byte != 0) || bytes[312..320] != [0u8; 8] {
            return Err(PoolV1PairForestAccountErrorV1::NonZeroReserved);
        }
        if bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING {
            return Err(PoolV1PairForestAccountErrorV1::WrongFormatBinding);
        }
        let has_checkpoint = match bytes[MASTER_HAS_CHECKPOINT_OFFSET] {
            0 => false,
            1 => true,
            _ => return Err(PoolV1PairForestAccountErrorV1::InvalidBoolean),
        };
        let identity = decode_pool_identity_v1(&bytes[MASTER_IDENTITY_OFFSET..MASTER_POLICY_OFFSET])
            .map_err(|_| PoolV1PairForestAccountErrorV1::Identity)?;
        let verifier_policy = decode_verifier_policy_v1(&bytes[MASTER_POLICY_OFFSET..312])
            .map_err(|_| PoolV1PairForestAccountErrorV1::Policy)?;
        let mut last_checkpoint_lane_sequences = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
        for (lane, sequence) in last_checkpoint_lane_sequences.iter_mut().enumerate() {
            let start = MASTER_LAST_SEQUENCES_OFFSET + 8 * lane;
            *sequence = u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap());
        }
        let master = PoolV1PairForestMasterV1 {
            bump: bytes[7],
            vault_authority_bump: bytes[50],
            identity,
            verifier_policy,
            initialized_lane_mask: bytes[MASTER_INITIALIZED_MASK_OFFSET],
            has_checkpoint,
            next_checkpoint_sequence: u64::from_le_bytes(
                bytes[MASTER_NEXT_CHECKPOINT_OFFSET..MASTER_INITIALIZED_MASK_OFFSET]
                    .try_into()
                    .unwrap(),
            ),
            last_checkpoint_lane_sequences,
        };
        validate_master_old(&master)?;
        Ok(master)
    }

    fn decode_pool_v1_pair_forest_checkpoint_v1_old(
        bytes: &[u8],
    ) -> Result<PoolV1PairForestCheckpointV1, PoolV1PairForestAccountErrorV1> {
        if bytes.len() != POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES {
            return Err(PoolV1PairForestAccountErrorV1::WrongLength);
        }
        if bytes[..4] != POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC {
            return Err(PoolV1PairForestAccountErrorV1::WrongMagic);
        }
        if bytes[4] != POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION {
            return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
        }
        if bytes[5] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8 {
            return Err(PoolV1PairForestAccountErrorV1::WrongLaneCount);
        }
        if bytes[6] != POOL_V1_DIGEST_ENCODING_VERSION {
            return Err(PoolV1PairForestAccountErrorV1::WrongDigestEncoding);
        }
        if bytes[176..].iter().any(|byte| *byte != 0) {
            return Err(PoolV1PairForestAccountErrorV1::NonZeroReserved);
        }
        let master: [u8; 32] = bytes[CHECKPOINT_MASTER_OFFSET..CHECKPOINT_DOMAIN_OFFSET]
            .try_into()
            .unwrap();
        let deployment_domain: [u8; 32] = bytes[CHECKPOINT_DOMAIN_OFFSET..CHECKPOINT_SEQUENCE_OFFSET]
            .try_into()
            .unwrap();
        if master == [0u8; 32] || deployment_domain == [0u8; 32] {
            return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
        }
        let global_root = decode_digest_canonical(
            bytes[CHECKPOINT_GLOBAL_ROOT_OFFSET..CHECKPOINT_LANE_SEQUENCES_OFFSET]
                .try_into()
                .unwrap(),
        )
        .map_err(|_| PoolV1PairForestAccountErrorV1::NonCanonicalDigest)?;
        let mut lane_sequences = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
        for (lane, sequence) in lane_sequences.iter_mut().enumerate() {
            let start = CHECKPOINT_LANE_SEQUENCES_OFFSET + 8 * lane;
            *sequence = u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap());
            if *sequence > POOL_V1_PAIR_CAPACITY {
                return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
            }
        }
        Ok(PoolV1PairForestCheckpointV1 {
            bump: bytes[7],
            master,
            deployment_domain,
            checkpoint_sequence: u64::from_le_bytes(
                bytes[CHECKPOINT_SEQUENCE_OFFSET..CHECKPOINT_GLOBAL_ROOT_OFFSET]
                    .try_into()
                    .unwrap(),
            ),
            global_root,
            lane_sequences,
        })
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
    }

    const EDGE_SEQUENCES: [u64; 7] = [
        0,
        1,
        POOL_V1_PAIR_CAPACITY - 1,
        POOL_V1_PAIR_CAPACITY,
        POOL_V1_PAIR_CAPACITY + 1,
        u64::MAX - 1,
        u64::MAX,
    ];

    fn sequence(rng: &mut Rng) -> u64 {
        match rng.next() % 4 {
            0 => EDGE_SEQUENCES[(rng.next() % 7) as usize],
            1 => rng.next() % (POOL_V1_PAIR_CAPACITY + 2),
            2 => rng.next(),
            _ => 0,
        }
    }

    fn digest_word(rng: &mut Rng) -> u32 {
        match rng.next() % 4 {
            0 => P - 1,
            1 => P,
            2 => rng.next() as u32,
            _ => (rng.next() % u64::from(P)) as u32,
        }
    }

    fn valid_master(rng: &mut Rng) -> [u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] {
        loop {
            let has_checkpoint = rng.next() % 2 == 0;
            let mut sequences = [0u64; 8];
            if has_checkpoint {
                for s in sequences.iter_mut() {
                    *s = rng.next() % (POOL_V1_PAIR_CAPACITY + 1);
                }
            }
            let immutable = rng.next() % 2 == 0;
            let master = PoolV1PairForestMasterV1 {
                bump: rng.byte(),
                vault_authority_bump: 0,
                identity: PoolIdentityV1 {
                    pool: [rng.byte() | 1; 32],
                    asset_mint: [rng.byte() | 1; 32],
                    token_program: [rng.byte() | 1; 32],
                    asset_id: aspis_core::field::M31((rng.next() % u64::from(P)) as u32),
                    deployment_domain: [rng.byte() | 1; 32],
                },
                verifier_policy: VerifierPolicyV1 {
                    flags: if immutable { 1 | (rng.byte() & 2) } else { 0 },
                    registry_program: [rng.byte() | 1; 32],
                    registry_authority: if immutable { [0u8; 32] } else { [rng.byte() | 1; 32] },
                    policy_binding: [rng.byte() | 1; 32],
                },
                initialized_lane_mask: rng.byte(),
                has_checkpoint,
                next_checkpoint_sequence: if has_checkpoint { 1 + rng.next() % 1000 } else { 0 },
                last_checkpoint_lane_sequences: sequences,
            };
            if let Ok(image) = encode_pool_v1_pair_forest_master_v1(&master) {
                assert_eq!(decode_pool_v1_pair_forest_master_v1(&image), Ok(master));
                return image;
            }
        }
    }

    fn valid_checkpoint(rng: &mut Rng) -> [u8; POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES] {
        let checkpoint = PoolV1PairForestCheckpointV1 {
            bump: rng.byte(),
            master: [rng.byte() | 1; 32],
            deployment_domain: [rng.byte() | 1; 32],
            checkpoint_sequence: rng.next(),
            global_root: core::array::from_fn(|_| {
                aspis_core::field::M31((rng.next() % u64::from(P)) as u32)
            }),
            lane_sequences: core::array::from_fn(|_| rng.next() % (POOL_V1_PAIR_CAPACITY + 1)),
        };
        let image = encode_pool_v1_pair_forest_checkpoint_v1(&checkpoint).unwrap();
        assert_eq!(decode_pool_v1_pair_forest_checkpoint_v1(&image), Ok(checkpoint));
        image
    }

    fn compare_master(bytes: &[u8]) -> bool {
        let new = decode_pool_v1_pair_forest_master_v1(bytes);
        assert_eq!(new, decode_pool_v1_pair_forest_master_v1_old(bytes), "{bytes:?}");
        new.is_ok()
    }

    fn compare_checkpoint(bytes: &[u8]) -> bool {
        let new = decode_pool_v1_pair_forest_checkpoint_v1(bytes);
        assert_eq!(new, decode_pool_v1_pair_forest_checkpoint_v1_old(bytes), "{bytes:?}");
        new.is_ok()
    }

    /// Every single-byte corruption (every position, every value) of valid
    /// master and checkpoint images, and every length from 0 to the image
    /// length plus 8.
    #[test]
    fn decoders_equal_the_old_text_on_every_single_byte_corruption() {
        let mut rng = Rng(0x5eed_a5b1_7c3d_0001);
        let mut accepted = 0usize;
        let mut cases = 0usize;
        for _ in 0..4 {
            let image = valid_master(&mut rng);
            for position in 0..image.len() {
                for value in 0..=255u8 {
                    let mut corrupted = image;
                    corrupted[position] = value;
                    accepted += usize::from(compare_master(&corrupted));
                    cases += 1;
                }
            }
            let mut long = image.to_vec();
            long.extend_from_slice(&[0u8; 8]);
            for length in 0..long.len() {
                compare_master(&long[..length]);
                cases += 1;
            }
            let image = valid_checkpoint(&mut rng);
            for position in 0..image.len() {
                for value in 0..=255u8 {
                    let mut corrupted = image;
                    corrupted[position] = value;
                    accepted += usize::from(compare_checkpoint(&corrupted));
                    cases += 1;
                }
            }
            let mut long = image.to_vec();
            long.extend_from_slice(&[0u8; 8]);
            for length in 0..long.len() {
                compare_checkpoint(&long[..length]);
                cases += 1;
            }
        }
        assert!(cases > 590_000 && accepted > 1000, "{cases} {accepted}");
    }

    /// Random images that keep the fixed header (so the lane and reserved
    /// checks are reached), with lane sequences drawn around the capacity.
    #[test]
    fn decoders_equal_the_old_text_on_random_images() {
        let mut rng = Rng(0x0dd5_eed0_0000_0002);
        let mut accepted = [0usize; 2];
        for case in 0..150_000usize {
            let mut master = valid_master(&mut rng);
            let edits = rng.next() % 4;
            for _ in 0..edits {
                let lane = (rng.next() % 8) as usize;
                let start = MASTER_LAST_SEQUENCES_OFFSET + 8 * lane;
                master[start..start + 8].copy_from_slice(&sequence(&mut rng).to_le_bytes());
            }
            if case % 5 == 0 {
                master[51 + (rng.next() % 13) as usize] = rng.byte();
            }
            if case % 7 == 0 {
                master[MASTER_HAS_CHECKPOINT_OFFSET] = rng.byte() % 3;
            }
            accepted[0] += usize::from(compare_master(&master));

            let mut checkpoint = valid_checkpoint(&mut rng);
            for _ in 0..(rng.next() % 4) {
                let lane = (rng.next() % 8) as usize;
                let start = CHECKPOINT_LANE_SEQUENCES_OFFSET + 8 * lane;
                checkpoint[start..start + 8].copy_from_slice(&sequence(&mut rng).to_le_bytes());
            }
            if case % 5 == 0 {
                checkpoint[176 + (rng.next() % 16) as usize] = rng.byte();
            }
            if case % 3 == 0 {
                let word = (rng.next() % 8) as usize;
                let start = CHECKPOINT_GLOBAL_ROOT_OFFSET + 4 * word;
                checkpoint[start..start + 4].copy_from_slice(&digest_word(&mut rng).to_le_bytes());
            }
            if case % 11 == 0 {
                checkpoint[CHECKPOINT_MASTER_OFFSET..CHECKPOINT_DOMAIN_OFFSET].fill(0);
            }
            accepted[1] += usize::from(compare_checkpoint(&checkpoint));
        }
        assert!(accepted[0] > 10_000 && accepted[1] > 10_000, "{accepted:?}");
    }

    /// `validate_master` directly, on random masters with sequences around
    /// the capacity, including masters no encoder would produce.
    #[test]
    fn validate_master_equals_the_old_text() {
        let mut rng = Rng(0x7a11_da7e_0000_0003);
        for _ in 0..200_000usize {
            let bytes = valid_master(&mut rng);
            let mut master = decode_pool_v1_pair_forest_master_v1(&bytes).unwrap();
            for lane in 0..8 {
                if rng.next() % 3 == 0 {
                    master.last_checkpoint_lane_sequences[lane] = sequence(&mut rng);
                }
            }
            if rng.next() % 4 == 0 {
                master.has_checkpoint = !master.has_checkpoint;
            }
            if rng.next() % 4 == 0 {
                master.next_checkpoint_sequence = sequence(&mut rng);
            }
            if rng.next() % 9 == 0 {
                master.identity.pool = [0u8; 32];
            }
            if rng.next() % 9 == 0 {
                master.verifier_policy.flags = rng.byte();
            }
            assert_eq!(validate_master(&master), validate_master_old(&master), "{master:?}");
        }
        for edge in EDGE_SEQUENCES {
            assert_eq!(
                any_lane_sequence_above_capacity(&[edge; 8]),
                edge > POOL_V1_PAIR_CAPACITY
            );
        }
        assert!(!any_nonzero_byte(&[]));
        assert!(any_nonzero_byte(&[0, 0, 1]));
    }
}

/// `checkpoint_lane_progress_v1` against the frozen progress loop of `plan_pool_v1_pair_forest_checkpoint_v1`.
#[cfg(test)]
mod x2c_checkpoint_progress_differential {
    use super::*;

    fn frozen(sequences: &[u64; POOL_V1_PAIR_FOREST_LANE_COUNT], last: &[u64; POOL_V1_PAIR_FOREST_LANE_COUNT]) -> u8 {
        let mut progressed = false;
        for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
            if sequences[lane] < last[lane] {
                return 1;
            }
            progressed |= sequences[lane] > last[lane];
        }
        if !progressed {
            return 2;
        }
        0
    }

    #[test]
    fn x2c_same_result_as_frozen_loop() {
        let mut seed = 3u64;
        for _ in 0..100_000 {
            let mut a = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
            let mut b = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
            for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                a[lane] = (seed >> 33) % 3;
                b[lane] = (seed >> 40) % 3;
            }
            assert_eq!(checkpoint_lane_progress_v1(&a, &b), frozen(&a, &b));
        }
    }
}

/// Differential test of `decode_pool_v1_pair_forest_lane_state_v1` against its frozen body (commit 3d700effcabe,
/// pair_forest_accounts.rs 335-380). The frozen body is kept verbatim; adapted only by its name and by dropping
/// `pub`. Both bodies call the shipped `IncrementalMerkleTreeV1::decode_with_empty_roots` (which has its own
/// differential test in incremental_merkle.rs).
#[cfg(test)]
mod differential_decode_pool_v1_pair_forest_lane_state_v1 {
    extern crate std;
    use super::*;
    use crate::pool_v1::{pool_v1_empty_roots, pool_v1_tree_parent};
    use aspis_core::field::M31;

    fn frozen_decode_pool_v1_pair_forest_lane_state_v1(
        bytes: &[u8],
        pair_empty_roots: &[Digest; POOL_V1_TREE_DEPTH + 1],
    ) -> Result<PoolV1PairForestLaneStateV1, PoolV1PairForestAccountErrorV1> {
        if bytes.len() != POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES {
            return Err(PoolV1PairForestAccountErrorV1::WrongLength);
        }
        if bytes[..4] != POOL_V1_PAIR_FOREST_LANE_MAGIC {
            return Err(PoolV1PairForestAccountErrorV1::WrongMagic);
        }
        if bytes[4] != POOL_V1_PAIR_FOREST_LANE_VERSION {
            return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
        }
        if usize::from(bytes[5]) >= POOL_V1_PAIR_FOREST_LANE_COUNT {
            return Err(PoolV1PairForestAccountErrorV1::InvalidLane);
        }
        if bytes[6] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8 {
            return Err(PoolV1PairForestAccountErrorV1::WrongLaneCount);
        }
        if bytes[7] != POOL_V1_TREE_DEPTH as u8 {
            return Err(PoolV1PairForestAccountErrorV1::WrongDepth);
        }
        if bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING {
            return Err(PoolV1PairForestAccountErrorV1::WrongFormatBinding);
        }
        let master: [u8; 32] = bytes[LANE_MASTER_OFFSET..72].try_into().unwrap();
        if master == [0u8; 32] {
            return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
        }
        if bytes[73..LANE_TREE_OFFSET].iter().any(|byte| *byte != 0) {
            return Err(PoolV1PairForestAccountErrorV1::NonZeroReserved);
        }
        let tree = IncrementalMerkleTreeV1::decode_with_empty_roots(
            &bytes[LANE_TREE_OFFSET..],
            pair_empty_roots,
        )?;
        if tree.next_leaf_index > POOL_V1_PAIR_CAPACITY {
            return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
        }
        Ok(PoolV1PairForestLaneStateV1 {
            bump: bytes[72],
            master,
            lane_id: bytes[5],
            tree,
        })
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
        fn byte(&mut self) -> u8 {
            self.next() as u8
        }
        /// A canonical digest limb: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn canonical(&mut self) -> M31 {
            M31(match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            })
        }
        fn digest(&mut self) -> Digest {
            core::array::from_fn(|_| self.canonical())
        }
        /// A lane sequence: an edge (0, 1, capacity - 1, capacity, capacity + 1, u64::MAX - 1, u64::MAX), uniform up
        /// to the capacity, or any u64.
        fn sequence(&mut self) -> u64 {
            const EDGES: [u64; 7] = [
                0,
                1,
                POOL_V1_PAIR_CAPACITY - 1,
                POOL_V1_PAIR_CAPACITY,
                POOL_V1_PAIR_CAPACITY + 1,
                u64::MAX - 1,
                u64::MAX,
            ];
            match self.next() % 8 {
                0 | 1 => EDGES[(self.next() % 7) as usize],
                2 => self.next(),
                _ => self.next() % (POOL_V1_PAIR_CAPACITY + 1),
            }
        }
    }

    fn error_index(error: PoolV1PairForestAccountErrorV1) -> usize {
        use PoolV1PairForestAccountErrorV1 as A;
        match error {
            A::WrongLength => 1,
            A::WrongMagic => 2,
            A::WrongVersion => 3,
            A::WrongLaneCount => 4,
            A::WrongDigestEncoding => 5,
            A::WrongDepth => 6,
            A::WrongFormatBinding => 7,
            A::NonZeroReserved => 8,
            A::ZeroRequiredBinding => 9,
            A::InvalidBoolean => 10,
            A::InvalidMasterState => 11,
            A::InvalidLane => 12,
            A::LaneMasterMismatch => 13,
            A::LaneOrderMismatch => 14,
            A::LaneSequenceDecreased => 15,
            A::DuplicateCheckpoint => 16,
            A::CheckpointSequenceOverflow => 17,
            A::NonCanonicalDigest => 18,
            A::Identity => 19,
            A::Policy => 20,
            A::Tree(_) => 21,
        }
    }

    /// Outcome names in the order of `error_index` (0 = accepted).
    const OUTCOMES: [&str; 22] = [
        "Ok", "WrongLength", "WrongMagic", "WrongVersion", "WrongLaneCount", "WrongDigestEncoding", "WrongDepth",
        "WrongFormatBinding", "NonZeroReserved", "ZeroRequiredBinding", "InvalidBoolean", "InvalidMasterState",
        "InvalidLane", "LaneMasterMismatch", "LaneOrderMismatch", "LaneSequenceDecreased", "DuplicateCheckpoint",
        "CheckpointSequenceOverflow", "NonCanonicalDigest", "Identity", "Policy", "Tree",
    ];

    fn summary(seen: &[usize; 22]) -> std::string::String {
        let mut out = std::string::String::new();
        for (k, n) in seen.iter().enumerate() {
            if *n > 0 {
                out.push_str(&std::format!("{} {}, ", OUTCOMES[k], n));
            }
        }
        out
    }

    fn pair_empty_roots() -> [Digest; POOL_V1_TREE_DEPTH + 1] {
        let ordinary = pool_v1_empty_roots();
        core::array::from_fn(|level| {
            if level < POOL_V1_TREE_DEPTH {
                ordinary[level + 1]
            } else {
                pool_v1_tree_parent(&ordinary[POOL_V1_TREE_DEPTH], &ordinary[POOL_V1_TREE_DEPTH])
            }
        })
    }

    /// Valid lane images (each checked to decode to its lane): trees with 0, 1, 2, 3 and 5 appended leaves and a
    /// full tree (index 2^20, empty frontier), lane ids 0 to 7, bumps 0, 255 and random, random masters.
    fn images(rng: &mut Rng, empty: &[Digest; POOL_V1_TREE_DEPTH + 1]) -> alloc::vec::Vec<[u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES]> {
        let mut out = alloc::vec::Vec::new();
        let mut trees = alloc::vec::Vec::new();
        let mut tree = IncrementalMerkleTreeV1 {
            next_leaf_index: 0,
            root: empty[POOL_V1_TREE_DEPTH],
            frontier: core::array::from_fn(|level| empty[level]),
        };
        for leaves in 0..=5u64 {
            if leaves != 4 {
                trees.push(tree);
            }
            tree = tree.append_one_with_empty_roots(rng.digest(), empty).unwrap().0;
        }
        trees.push(IncrementalMerkleTreeV1 {
            next_leaf_index: POOL_V1_PAIR_CAPACITY,
            root: rng.digest(),
            frontier: core::array::from_fn(|level| empty[level]),
        });
        for (k, tree) in trees.into_iter().enumerate() {
            let lane = PoolV1PairForestLaneStateV1 {
                bump: [0, 255, rng.byte()][k % 3],
                master: core::array::from_fn(|_| rng.byte() | 1),
                lane_id: (k % 8) as u8,
                tree,
            };
            let image = encode_pool_v1_pair_forest_lane_state_v1(&lane, empty).unwrap();
            assert_eq!(decode_pool_v1_pair_forest_lane_state_v1(&image, empty), Ok(lane));
            out.push(image);
        }
        out
    }

    fn compare(bytes: &[u8], empty: &[Digest; POOL_V1_TREE_DEPTH + 1], seen: &mut [usize; 22]) {
        let new = decode_pool_v1_pair_forest_lane_state_v1(bytes, empty);
        assert_eq!(new, frozen_decode_pool_v1_pair_forest_lane_state_v1(bytes, empty), "{bytes:?}");
        seen[match new {
            Ok(_) => 0,
            Err(e) => error_index(e),
        }] += 1;
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x1a7e_0000_0000_0006);
        let empty = pair_empty_roots();
        let mut seen = [0usize; 22];
        let mut cases = 0usize;
        let images = images(&mut rng, &empty);
        assert_eq!(images.len(), 6);
        for image in &images {
            compare(image, &empty, &mut seen);
            cases += 1;
            // Every value of every header byte (magic, version, lane id, lane count, depth, format binding,
            // master, bump, reserved bytes 73..80).
            for position in 0..LANE_TREE_OFFSET {
                for value in 0..=255u8 {
                    let mut corrupted = *image;
                    corrupted[position] = value;
                    compare(&corrupted, &empty, &mut seen);
                    cases += 1;
                }
            }
            // Six values at every tree byte.
            for position in LANE_TREE_OFFSET..POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES {
                for value in [0u8, 1, 0x7f, 0x80, 0xff, image[position] ^ 1] {
                    let mut corrupted = *image;
                    corrupted[position] = value;
                    compare(&corrupted, &empty, &mut seen);
                    cases += 1;
                }
            }
            // Every length from 0 to the account length plus 8 (one byte short, exact, one byte long among them).
            let mut long = image.to_vec();
            long.extend_from_slice(&[0u8; 8]);
            for length in 0..=long.len() {
                compare(&long[..length], &empty, &mut seen);
                cases += 1;
            }
        }
        // Random images: several reserved, master, lane id and tree-index bytes changed at once.
        for _ in 0..20_000 {
            let mut image = images[(rng.next() % 6) as usize];
            for _ in 0..(1 + rng.next() % 3) {
                match rng.next() % 5 {
                    0 => image[73 + (rng.next() % 7) as usize] = rng.byte(),
                    1 => image[LANE_MASTER_OFFSET..72].fill(0),
                    2 => image[5] = rng.byte() % 10,
                    3 => {
                        let start = LANE_TREE_OFFSET + 8;
                        image[start..start + 8].copy_from_slice(&rng.sequence().to_le_bytes());
                    }
                    _ => image[(rng.next() % 768) as usize] = rng.byte(),
                }
            }
            compare(&image, &empty, &mut seen);
            cases += 1;
        }
        assert_eq!(cases, 6 * (1 + 80 * 256 + 688 * 6 + 777) + 20_000);
        assert!(seen[0] > 1_000 && seen[8] > 1_000 && seen[9] > 0 && seen[12] > 0 && seen[21] > 1_000, "{seen:?}");
        std::println!(
            "differential_decode_pool_v1_pair_forest_lane_state_v1: {cases} cases; {}{} ms",
            summary(&seen),
            start.elapsed().as_millis()
        );
    }
}

/// Differential test of `encode_pool_v1_pair_forest_checkpoint_v1` against its frozen body (commit 3d700effcabe,
/// pair_forest_accounts.rs 382-416). The frozen body is kept verbatim; adapted only by its name and by dropping
/// `pub`. The complete result is compared: the 192 output bytes or the error value.
#[cfg(test)]
mod differential_encode_pool_v1_pair_forest_checkpoint_v1 {
    extern crate std;
    use super::*;
    use aspis_core::field::M31;

    fn frozen_encode_pool_v1_pair_forest_checkpoint_v1(
        checkpoint: &PoolV1PairForestCheckpointV1,
    ) -> Result<[u8; POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES], PoolV1PairForestAccountErrorV1> {
        if checkpoint.master == [0u8; 32] || checkpoint.deployment_domain == [0u8; 32] {
            return Err(PoolV1PairForestAccountErrorV1::ZeroRequiredBinding);
        }
        if !digest_is_canonical(&checkpoint.global_root) {
            return Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest);
        }
        if checkpoint
            .lane_sequences
            .iter()
            .any(|sequence| *sequence > POOL_V1_PAIR_CAPACITY)
        {
            return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
        }
        let mut output = [0u8; POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES];
        output[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC);
        output[4] = POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION;
        output[5] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
        output[6] = POOL_V1_DIGEST_ENCODING_VERSION;
        output[7] = checkpoint.bump;
        output[CHECKPOINT_MASTER_OFFSET..CHECKPOINT_DOMAIN_OFFSET].copy_from_slice(&checkpoint.master);
        output[CHECKPOINT_DOMAIN_OFFSET..CHECKPOINT_SEQUENCE_OFFSET]
            .copy_from_slice(&checkpoint.deployment_domain);
        output[CHECKPOINT_SEQUENCE_OFFSET..CHECKPOINT_GLOBAL_ROOT_OFFSET]
            .copy_from_slice(&checkpoint.checkpoint_sequence.to_le_bytes());
        output[CHECKPOINT_GLOBAL_ROOT_OFFSET..CHECKPOINT_LANE_SEQUENCES_OFFSET]
            .copy_from_slice(&encode_digest_canonical(&checkpoint.global_root));
        for (lane, sequence) in checkpoint.lane_sequences.iter().enumerate() {
            let start = CHECKPOINT_LANE_SEQUENCES_OFFSET + 8 * lane;
            output[start..start + 8].copy_from_slice(&sequence.to_le_bytes());
        }
        Ok(output)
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
        fn byte(&mut self) -> u8 {
            self.next() as u8
        }
        /// A canonical digest limb: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn canonical(&mut self) -> M31 {
            M31(match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            })
        }
        fn digest(&mut self) -> Digest {
            core::array::from_fn(|_| self.canonical())
        }
        /// A digest with, with probability 1/4, one limb replaced by p, p + 1, 2^31 or u32::MAX.
        fn maybe_noncanonical_digest(&mut self) -> Digest {
            let mut d = self.digest();
            if self.next() % 4 == 0 {
                d[(self.next() % 8) as usize] = M31([P, P + 1, 1 << 31, u32::MAX][(self.next() % 4) as usize]);
            }
            d
        }
        /// 32 bytes: all zero, one non-zero byte, or random non-zero bytes.
        fn binding(&mut self, zero_one_in: u64) -> [u8; 32] {
            if self.next() % zero_one_in == 0 {
                return [0u8; 32];
            }
            if self.next() % 4 == 0 {
                let mut b = [0u8; 32];
                b[(self.next() % 32) as usize] = 1 + (self.next() % 255) as u8;
                return b;
            }
            core::array::from_fn(|_| self.byte() | 1)
        }
        /// A lane sequence: an edge (0, 1, capacity - 1, capacity, capacity + 1, u64::MAX - 1, u64::MAX), uniform up
        /// to the capacity, or any u64.
        fn sequence(&mut self) -> u64 {
            const EDGES: [u64; 7] = [
                0,
                1,
                POOL_V1_PAIR_CAPACITY - 1,
                POOL_V1_PAIR_CAPACITY,
                POOL_V1_PAIR_CAPACITY + 1,
                u64::MAX - 1,
                u64::MAX,
            ];
            match self.next() % 8 {
                0 | 1 => EDGES[(self.next() % 7) as usize],
                2 => self.next(),
                _ => self.next() % (POOL_V1_PAIR_CAPACITY + 1),
            }
        }
    }

    fn error_index(error: PoolV1PairForestAccountErrorV1) -> usize {
        use PoolV1PairForestAccountErrorV1 as A;
        match error {
            A::WrongLength => 1,
            A::WrongMagic => 2,
            A::WrongVersion => 3,
            A::WrongLaneCount => 4,
            A::WrongDigestEncoding => 5,
            A::WrongDepth => 6,
            A::WrongFormatBinding => 7,
            A::NonZeroReserved => 8,
            A::ZeroRequiredBinding => 9,
            A::InvalidBoolean => 10,
            A::InvalidMasterState => 11,
            A::InvalidLane => 12,
            A::LaneMasterMismatch => 13,
            A::LaneOrderMismatch => 14,
            A::LaneSequenceDecreased => 15,
            A::DuplicateCheckpoint => 16,
            A::CheckpointSequenceOverflow => 17,
            A::NonCanonicalDigest => 18,
            A::Identity => 19,
            A::Policy => 20,
            A::Tree(_) => 21,
        }
    }

    /// Outcome names in the order of `error_index` (0 = accepted).
    const OUTCOMES: [&str; 22] = [
        "Ok", "WrongLength", "WrongMagic", "WrongVersion", "WrongLaneCount", "WrongDigestEncoding", "WrongDepth",
        "WrongFormatBinding", "NonZeroReserved", "ZeroRequiredBinding", "InvalidBoolean", "InvalidMasterState",
        "InvalidLane", "LaneMasterMismatch", "LaneOrderMismatch", "LaneSequenceDecreased", "DuplicateCheckpoint",
        "CheckpointSequenceOverflow", "NonCanonicalDigest", "Identity", "Policy", "Tree",
    ];

    fn summary(seen: &[usize; 22]) -> std::string::String {
        let mut out = std::string::String::new();
        for (k, n) in seen.iter().enumerate() {
            if *n > 0 {
                out.push_str(&std::format!("{} {}, ", OUTCOMES[k], n));
            }
        }
        out
    }

    fn compare(checkpoint: &PoolV1PairForestCheckpointV1, seen: &mut [usize; 22]) {
        let new = encode_pool_v1_pair_forest_checkpoint_v1(checkpoint);
        assert_eq!(new, frozen_encode_pool_v1_pair_forest_checkpoint_v1(checkpoint), "{checkpoint:?}");
        seen[match new {
            Ok(_) => 0,
            Err(e) => error_index(e),
        }] += 1;
    }

    fn valid(rng: &mut Rng) -> PoolV1PairForestCheckpointV1 {
        PoolV1PairForestCheckpointV1 {
            bump: rng.byte(),
            master: core::array::from_fn(|_| rng.byte() | 1),
            deployment_domain: core::array::from_fn(|_| rng.byte() | 1),
            checkpoint_sequence: rng.next(),
            global_root: rng.digest(),
            lane_sequences: core::array::from_fn(|_| rng.next() % (POOL_V1_PAIR_CAPACITY + 1)),
        }
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0xe9c0_de00_0000_0007);
        let mut seen = [0usize; 22];
        let mut cases = 0usize;
        let sequences = [0, 1, POOL_V1_PAIR_CAPACITY - 1, POOL_V1_PAIR_CAPACITY, POOL_V1_PAIR_CAPACITY + 1, u64::MAX - 1, u64::MAX];
        let limbs = [0, 1, 2, P - 2, P - 1, P, P + 1, 1 << 31, u32::MAX];
        // From valid checkpoints: each lane sequence at each edge; each root limb at each edge; the bump, the
        // checkpoint sequence at their edges; master and domain zero or with one non-zero byte at each position.
        for _ in 0..50 {
            let base = valid(&mut rng);
            compare(&base, &mut seen);
            cases += 1;
            for lane in 0..8 {
                for &s in &sequences {
                    let mut c = base;
                    c.lane_sequences[lane] = s;
                    compare(&c, &mut seen);
                    cases += 1;
                }
            }
            for limb in 0..8 {
                for &v in &limbs {
                    let mut c = base;
                    c.global_root[limb] = M31(v);
                    compare(&c, &mut seen);
                    cases += 1;
                }
            }
            for bump in [0u8, 1, 254, 255] {
                for s in [0u64, 1, u64::MAX - 1, u64::MAX] {
                    let mut c = base;
                    c.bump = bump;
                    c.checkpoint_sequence = s;
                    compare(&c, &mut seen);
                    cases += 1;
                }
            }
            for position in 0..32 {
                for field in 0..2 {
                    let mut c = base;
                    if field == 0 {
                        c.master = [0u8; 32];
                    } else {
                        c.deployment_domain = [0u8; 32];
                    }
                    compare(&c, &mut seen);
                    if field == 0 {
                        c.master[position] = 1;
                    } else {
                        c.deployment_domain[position] = 1;
                    }
                    compare(&c, &mut seen);
                    cases += 2;
                }
            }
        }
        // Random checkpoints: every field drawn with its edge values, several errors at once possible.
        for _ in 0..300_000 {
            let c = PoolV1PairForestCheckpointV1 {
                bump: rng.byte(),
                master: rng.binding(16),
                deployment_domain: rng.binding(16),
                checkpoint_sequence: rng.sequence(),
                global_root: rng.maybe_noncanonical_digest(),
                lane_sequences: if rng.next() % 2 == 0 {
                    core::array::from_fn(|_| rng.next() % (POOL_V1_PAIR_CAPACITY + 1))
                } else {
                    core::array::from_fn(|_| rng.sequence())
                },
            };
            compare(&c, &mut seen);
            cases += 1;
        }
        assert_eq!(cases, 50 * (1 + 8 * 7 + 8 * 9 + 16 + 32 * 2 * 2) + 300_000);
        assert!(seen[0] > 10_000 && seen[9] > 1_000 && seen[11] > 1_000 && seen[18] > 1_000, "{seen:?}");
        std::println!(
            "differential_encode_pool_v1_pair_forest_checkpoint_v1: {cases} cases; {}{} ms",
            summary(&seen),
            start.elapsed().as_millis()
        );
    }
}

/// Differential test of `plan_pool_v1_pair_forest_checkpoint_v1` as a whole against its frozen body (commit
/// 3d700effcabe, pair_forest_accounts.rs 476-537). The frozen body is kept verbatim; adapted only by its name and by
/// dropping `pub`. Both bodies call the shipped `validate_master` and `digest_is_canonical` (`validate_master` has
/// its own differential test above). The complete result is compared: the plan (next master and checkpoint) or the
/// error value.
#[cfg(test)]
mod differential_plan_pool_v1_pair_forest_checkpoint_v1 {
    extern crate std;
    use super::*;
    use aspis_core::field::M31;

    fn frozen_plan_pool_v1_pair_forest_checkpoint_v1(
        master: &PoolV1PairForestMasterV1,
        lanes: &[PoolV1PairForestLaneStateV1; POOL_V1_PAIR_FOREST_LANE_COUNT],
        global_root: Digest,
        checkpoint_bump: u8,
    ) -> Result<PoolV1PairForestCheckpointPlanV1, PoolV1PairForestAccountErrorV1> {
        validate_master(master)?;
        if master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK {
            return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
        }
        if !digest_is_canonical(&global_root) {
            return Err(PoolV1PairForestAccountErrorV1::NonCanonicalDigest);
        }
        let mut lane_sequences = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
        for (expected_lane, lane) in lanes.iter().enumerate() {
            if lane.master != master.identity.pool {
                return Err(PoolV1PairForestAccountErrorV1::LaneMasterMismatch);
            }
            if usize::from(lane.lane_id) != expected_lane {
                return Err(PoolV1PairForestAccountErrorV1::LaneOrderMismatch);
            }
            if lane.tree.next_leaf_index > POOL_V1_PAIR_CAPACITY {
                return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
            }
            lane_sequences[expected_lane] = lane.tree.next_leaf_index;
        }
        if master.has_checkpoint {
            let mut progressed = false;
            for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
                if lane_sequences[lane] < master.last_checkpoint_lane_sequences[lane] {
                    return Err(PoolV1PairForestAccountErrorV1::LaneSequenceDecreased);
                }
                progressed |= lane_sequences[lane] > master.last_checkpoint_lane_sequences[lane];
            }
            if !progressed {
                return Err(PoolV1PairForestAccountErrorV1::DuplicateCheckpoint);
            }
        }
        let next_sequence = master
            .next_checkpoint_sequence
            .checked_add(1)
            .ok_or(PoolV1PairForestAccountErrorV1::CheckpointSequenceOverflow)?;
        let checkpoint = PoolV1PairForestCheckpointV1 {
            bump: checkpoint_bump,
            master: master.identity.pool,
            deployment_domain: master.identity.deployment_domain,
            checkpoint_sequence: master.next_checkpoint_sequence,
            global_root,
            lane_sequences,
        };
        let next_master = PoolV1PairForestMasterV1 {
            has_checkpoint: true,
            next_checkpoint_sequence: next_sequence,
            last_checkpoint_lane_sequences: lane_sequences,
            ..*master
        };
        validate_master(&next_master)?;
        Ok(PoolV1PairForestCheckpointPlanV1 {
            next_master,
            checkpoint,
        })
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
        fn byte(&mut self) -> u8 {
            self.next() as u8
        }
        /// A canonical digest limb: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn canonical(&mut self) -> M31 {
            M31(match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            })
        }
        fn digest(&mut self) -> Digest {
            core::array::from_fn(|_| self.canonical())
        }
    }

    fn error_index(error: PoolV1PairForestAccountErrorV1) -> usize {
        use PoolV1PairForestAccountErrorV1 as A;
        match error {
            A::WrongLength => 1,
            A::WrongMagic => 2,
            A::WrongVersion => 3,
            A::WrongLaneCount => 4,
            A::WrongDigestEncoding => 5,
            A::WrongDepth => 6,
            A::WrongFormatBinding => 7,
            A::NonZeroReserved => 8,
            A::ZeroRequiredBinding => 9,
            A::InvalidBoolean => 10,
            A::InvalidMasterState => 11,
            A::InvalidLane => 12,
            A::LaneMasterMismatch => 13,
            A::LaneOrderMismatch => 14,
            A::LaneSequenceDecreased => 15,
            A::DuplicateCheckpoint => 16,
            A::CheckpointSequenceOverflow => 17,
            A::NonCanonicalDigest => 18,
            A::Identity => 19,
            A::Policy => 20,
            A::Tree(_) => 21,
        }
    }

    /// Outcome names in the order of `error_index` (0 = accepted).
    const OUTCOMES: [&str; 22] = [
        "Ok", "WrongLength", "WrongMagic", "WrongVersion", "WrongLaneCount", "WrongDigestEncoding", "WrongDepth",
        "WrongFormatBinding", "NonZeroReserved", "ZeroRequiredBinding", "InvalidBoolean", "InvalidMasterState",
        "InvalidLane", "LaneMasterMismatch", "LaneOrderMismatch", "LaneSequenceDecreased", "DuplicateCheckpoint",
        "CheckpointSequenceOverflow", "NonCanonicalDigest", "Identity", "Policy", "Tree",
    ];

    fn summary(seen: &[usize; 22]) -> std::string::String {
        let mut out = std::string::String::new();
        for (k, n) in seen.iter().enumerate() {
            if *n > 0 {
                out.push_str(&std::format!("{} {}, ", OUTCOMES[k], n));
            }
        }
        out
    }

    fn valid_master(rng: &mut Rng) -> PoolV1PairForestMasterV1 {
        let immutable = rng.next() % 2 == 0;
        let has_checkpoint = rng.next() % 4 != 0;
        PoolV1PairForestMasterV1 {
            bump: rng.byte(),
            vault_authority_bump: 0,
            identity: PoolIdentityV1 {
                pool: core::array::from_fn(|_| rng.byte() | 1),
                asset_mint: core::array::from_fn(|_| rng.byte() | 1),
                token_program: core::array::from_fn(|_| rng.byte() | 1),
                asset_id: rng.canonical(),
                deployment_domain: core::array::from_fn(|_| rng.byte() | 1),
            },
            verifier_policy: VerifierPolicyV1 {
                flags: if immutable { 1 | (rng.byte() & 2) } else { 0 },
                registry_program: core::array::from_fn(|_| rng.byte() | 1),
                registry_authority: if immutable { [0u8; 32] } else { core::array::from_fn(|_| rng.byte() | 1) },
                policy_binding: core::array::from_fn(|_| rng.byte() | 1),
            },
            initialized_lane_mask: POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
            has_checkpoint,
            next_checkpoint_sequence: if has_checkpoint {
                [1, 2, u64::MAX - 1, u64::MAX, 1 + rng.next() % 1000][(rng.next() % 5) as usize]
            } else {
                0
            },
            last_checkpoint_lane_sequences: [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
        }
    }

    /// A small lane sequence or an edge near the capacity (so equal, smaller and larger last sequences occur).
    fn lane_sequence(rng: &mut Rng) -> u64 {
        match rng.next() % 4 {
            0 => [POOL_V1_PAIR_CAPACITY - 1, POOL_V1_PAIR_CAPACITY][(rng.next() % 2) as usize],
            _ => rng.next() % 3,
        }
    }

    fn lane(rng: &mut Rng, pool: [u8; 32], lane_id: u8, next_leaf_index: u64) -> PoolV1PairForestLaneStateV1 {
        PoolV1PairForestLaneStateV1 {
            bump: rng.byte(),
            master: pool,
            lane_id,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index,
                root: rng.digest(),
                frontier: core::array::from_fn(|_| rng.digest()),
            },
        }
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x91a2_0000_0000_0008);
        let mut seen = [0usize; 22];
        let mut cases = 0usize;
        for n in 0..300_000u64 {
            let mut master = valid_master(&mut rng);
            let pool = master.identity.pool;
            let sequences: [u64; 8] = core::array::from_fn(|_| lane_sequence(&mut rng));
            let mut lanes: [PoolV1PairForestLaneStateV1; 8] =
                core::array::from_fn(|k| lane(&mut rng, pool, k as u8, sequences[k]));
            if master.has_checkpoint {
                // Last sequences equal to, one below or one above the lane sequences, within the capacity.
                for k in 0..8 {
                    master.last_checkpoint_lane_sequences[k] = match rng.next() % 6 {
                        0 => sequences[k].saturating_sub(1),
                        1 => (sequences[k] + 1).min(POOL_V1_PAIR_CAPACITY),
                        _ => sequences[k],
                    };
                }
            }
            let mut root = rng.digest();
            // From the fifth case on, up to three mutations, each a distinct check (several at once test which
            // check fails first).
            let mutations = if n % 5 == 0 { 0 } else { 1 + rng.next() % 3 };
            for _ in 0..mutations {
                let k = (rng.next() % 8) as usize;
                match rng.next() % 12 {
                    0 => master.identity.pool = [0u8; 32],
                    1 => master.identity.deployment_domain = [0u8; 32],
                    2 => master.verifier_policy.flags = rng.byte(),
                    3 => master.last_checkpoint_lane_sequences[k] = POOL_V1_PAIR_CAPACITY + 1 + rng.next() % 2,
                    4 => master.has_checkpoint = !master.has_checkpoint,
                    5 => master.initialized_lane_mask = rng.byte() & 0x7f,
                    6 => root[(rng.next() % 8) as usize] = M31([P, P + 1, u32::MAX][(rng.next() % 3) as usize]),
                    7 => lanes[k].master[(rng.next() % 32) as usize] ^= 1 << (rng.next() % 8),
                    8 => lanes.swap(k, (k + 1 + (rng.next() % 7) as usize) % 8),
                    9 => lanes[k].lane_id = [8, 255, (k as u8 + 1) % 8][(rng.next() % 3) as usize],
                    10 => lanes[k].tree.next_leaf_index = [POOL_V1_PAIR_CAPACITY + 1, u64::MAX][(rng.next() % 2) as usize],
                    _ => master.next_checkpoint_sequence = [u64::MAX, u64::MAX - 1, 0][(rng.next() % 3) as usize],
                }
            }
            let bump = rng.byte();
            let new = plan_pool_v1_pair_forest_checkpoint_v1(&master, &lanes, root, bump);
            assert_eq!(
                new,
                frozen_plan_pool_v1_pair_forest_checkpoint_v1(&master, &lanes, root, bump),
                "master {master:?} lanes {lanes:?} root {root:?} bump {bump}"
            );
            seen[match new {
                Ok(_) => 0,
                Err(e) => error_index(e),
            }] += 1;
            cases += 1;
        }
        assert_eq!(cases, 300_000);
        // Every error value the frozen planner returns is reached (validate_master's ZeroRequiredBinding, Policy
        // and InvalidMasterState; the planner's own InvalidMasterState, NonCanonicalDigest, LaneMasterMismatch,
        // LaneOrderMismatch, LaneSequenceDecreased, DuplicateCheckpoint, CheckpointSequenceOverflow).
        for k in [0, 9, 11, 13, 14, 15, 16, 17, 18, 20] {
            assert!(seen[k] > 100, "{}: {seen:?}", OUTCOMES[k]);
        }
        std::println!(
            "differential_plan_pool_v1_pair_forest_checkpoint_v1: {cases} cases; {}{} ms",
            summary(&seen),
            start.elapsed().as_millis()
        );
    }
}

/// Differential test of `checkpoint_lane_sequence_v1`, a function the rewrite introduced, against one iteration of
/// the frozen loop it replaces in `plan_pool_v1_pair_forest_checkpoint_v1` (commit 3d700effcabe,
/// pair_forest_accounts.rs 490-501). The three checks are kept verbatim; adapted only by taking the pool key as the
/// parameter `pool` (frozen: `master.identity.pool`) and returning the value the frozen loop stores into
/// `lane_sequences[expected_lane]`.
#[cfg(test)]
mod differential_checkpoint_lane_sequence_v1 {
    extern crate std;
    use super::*;
    use aspis_core::field::M31;

    fn frozen_iteration(
        lane: &PoolV1PairForestLaneStateV1,
        expected_lane: usize,
        pool: &[u8; 32],
    ) -> Result<u64, PoolV1PairForestAccountErrorV1> {
        if lane.master != *pool {
            return Err(PoolV1PairForestAccountErrorV1::LaneMasterMismatch);
        }
        if usize::from(lane.lane_id) != expected_lane {
            return Err(PoolV1PairForestAccountErrorV1::LaneOrderMismatch);
        }
        if lane.tree.next_leaf_index > POOL_V1_PAIR_CAPACITY {
            return Err(PoolV1PairForestAccountErrorV1::InvalidMasterState);
        }
        Ok(lane.tree.next_leaf_index)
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
        fn byte(&mut self) -> u8 {
            self.next() as u8
        }
        /// A canonical digest limb: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn canonical(&mut self) -> M31 {
            M31(match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            })
        }
        fn digest(&mut self) -> Digest {
            core::array::from_fn(|_| self.canonical())
        }
        /// 32 bytes: all zero, one non-zero byte, or random non-zero bytes.
        fn binding(&mut self, zero_one_in: u64) -> [u8; 32] {
            if self.next() % zero_one_in == 0 {
                return [0u8; 32];
            }
            if self.next() % 4 == 0 {
                let mut b = [0u8; 32];
                b[(self.next() % 32) as usize] = 1 + (self.next() % 255) as u8;
                return b;
            }
            core::array::from_fn(|_| self.byte() | 1)
        }
        /// A lane sequence: an edge (0, 1, capacity - 1, capacity, capacity + 1, u64::MAX - 1, u64::MAX), uniform up
        /// to the capacity, or any u64.
        fn sequence(&mut self) -> u64 {
            const EDGES: [u64; 7] = [
                0,
                1,
                POOL_V1_PAIR_CAPACITY - 1,
                POOL_V1_PAIR_CAPACITY,
                POOL_V1_PAIR_CAPACITY + 1,
                u64::MAX - 1,
                u64::MAX,
            ];
            match self.next() % 8 {
                0 | 1 => EDGES[(self.next() % 7) as usize],
                2 => self.next(),
                _ => self.next() % (POOL_V1_PAIR_CAPACITY + 1),
            }
        }
    }

    #[test]
    fn same_result_as_frozen_loop_iteration() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x1a9e_5e90_0000_0009);
        // [Ok, LaneMasterMismatch, LaneOrderMismatch, InvalidMasterState]
        let mut seen = [0usize; 4];
        let mut cases = 0usize;
        let indices = [0, 1, POOL_V1_PAIR_CAPACITY - 1, POOL_V1_PAIR_CAPACITY, POOL_V1_PAIR_CAPACITY + 1, u64::MAX];
        let expected_lanes = [0usize, 1, 2, 3, 4, 5, 6, 7, 8, 255, 256, usize::MAX];
        // Every lane id, every expected lane in and around 0..8, every index edge, three master relations.
        for lane_id in 0..=255u8 {
            for &expected_lane in &expected_lanes {
                for &index in &indices {
                    for relation in 0..3 {
                        let pool: [u8; 32] = core::array::from_fn(|_| rng.byte() | 1);
                        let mut master = pool;
                        match relation {
                            0 => {}
                            1 => master[(rng.next() % 32) as usize] ^= 1 << (rng.next() % 8),
                            _ => master = [0u8; 32],
                        }
                        let lane = PoolV1PairForestLaneStateV1 {
                            bump: rng.byte(),
                            master,
                            lane_id,
                            tree: IncrementalMerkleTreeV1 {
                                next_leaf_index: index,
                                root: rng.digest(),
                                frontier: core::array::from_fn(|_| rng.digest()),
                            },
                        };
                        let new = checkpoint_lane_sequence_v1(&lane, expected_lane, &pool);
                        assert_eq!(new, frozen_iteration(&lane, expected_lane, &pool), "{lane:?} {expected_lane} {pool:?}");
                        seen[match new {
                            Ok(_) => 0,
                            Err(PoolV1PairForestAccountErrorV1::LaneMasterMismatch) => 1,
                            Err(PoolV1PairForestAccountErrorV1::LaneOrderMismatch) => 2,
                            Err(PoolV1PairForestAccountErrorV1::InvalidMasterState) => 3,
                            Err(e) => panic!("unexpected {e:?}"),
                        }] += 1;
                        cases += 1;
                    }
                }
            }
        }
        // Random lanes, with the index drawn from the sequence edges.
        for _ in 0..100_000 {
            let pool: [u8; 32] = core::array::from_fn(|_| rng.byte() | 1);
            let lane = PoolV1PairForestLaneStateV1 {
                bump: rng.byte(),
                master: if rng.next() % 4 == 0 { rng.binding(4) } else { pool },
                lane_id: if rng.next() % 2 == 0 { (rng.next() % 8) as u8 } else { rng.byte() },
                tree: IncrementalMerkleTreeV1 {
                    next_leaf_index: rng.sequence(),
                    root: rng.digest(),
                    frontier: core::array::from_fn(|_| rng.digest()),
                },
            };
            let expected_lane = (rng.next() % 9) as usize;
            let new = checkpoint_lane_sequence_v1(&lane, expected_lane, &pool);
            assert_eq!(new, frozen_iteration(&lane, expected_lane, &pool), "{lane:?} {expected_lane} {pool:?}");
            seen[match new {
                Ok(_) => 0,
                Err(PoolV1PairForestAccountErrorV1::LaneMasterMismatch) => 1,
                Err(PoolV1PairForestAccountErrorV1::LaneOrderMismatch) => 2,
                Err(PoolV1PairForestAccountErrorV1::InvalidMasterState) => 3,
                Err(e) => panic!("unexpected {e:?}"),
            }] += 1;
            cases += 1;
        }
        assert_eq!(cases, 256 * 12 * 6 * 3 + 100_000);
        assert!(seen.iter().all(|n| *n > 1_000), "{seen:?}");
        std::println!(
            "differential_checkpoint_lane_sequence_v1: {cases} cases; Ok {}, LaneMasterMismatch {}, LaneOrderMismatch {}, \
             InvalidMasterState {}; {} ms",
            seen[0],
            seen[1],
            seen[2],
            seen[3],
            start.elapsed().as_millis()
        );
    }
}
