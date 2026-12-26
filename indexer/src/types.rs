//! Types and fail-closed commitment policy for the Aspis V2 finalised indexer.

use aspis_statement::pool_v1::f5w24_types::{
    LANE_COUNT_24, ROOT_PAGE_24_CAPACITY,
};
use aspis_statement::poseidon24::{
    decode_digest24_canonical, encode_digest24_canonical, pair_leaf_compress_24, Digest24,
    POSEIDON24_DIGEST_BYTES,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

pub const NOOP_PROGRAM_ID: &str = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV";
pub const INDEXER_STATE_MAGIC: &str = "ASIDX24V1";
pub const INDEXER_STATE_VERSION: u32 = 1;
pub const INDEXER_CHECKSUM_DOMAIN: &[u8] = b"aspis:v2:finalized-indexer:state:sha256:v1";

/// RPC commitment level. The indexer accepts only `Finalized`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum RpcCommitmentV2 {
    Processed,
    Confirmed,
    Finalized,
}

impl RpcCommitmentV2 {
    pub fn parse_strict(s: &str) -> Result<Self, IndexerError> {
        match s {
            "processed" => Ok(Self::Processed),
            "confirmed" => Ok(Self::Confirmed),
            "finalized" => Ok(Self::Finalized),
            other => Err(IndexerError::InvalidCommitment(other.to_owned())),
        }
    }

    pub fn require_finalized(self) -> Result<(), IndexerError> {
        if self == Self::Finalized {
            Ok(())
        } else {
            Err(IndexerError::NonFinalizedCommitment(self))
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IndexerError {
    InvalidCommitment(String),
    NonFinalizedCommitment(RpcCommitmentV2),
    UnsupportedTxVersion(String),
    MissingMeta(String),
    DuplicateSignature(String),
    SlotRegression { prev: u64, got: u64 },
    InvalidBase58(String),
    InvalidBase64(String),
    InvalidInstruction(String),
    InvalidAccount(String),
    PoolMismatch,
    MasterMismatch,
    DomainMismatch,
    LaneMismatch { expected: u8, got: u8 },
    StaleLeafIndex { lane: u8, expected: u64, got: u64 },
    CheckpointSequenceConflict { sequence: u64 },
    CheckpointRootMismatch { sequence: u64 },
    CheckpointLaneRegression { sequence: u64, lane: usize },
    MarkerAddressMismatch,
    DuplicateMarker,
    NonCanonicalDigest,
    TreeError(String),
    ReconciliationMismatch(String),
    Io(String),
    Json(String),
    ChecksumMismatch,
    Rpc(String),
}

impl std::fmt::Display for IndexerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Option B3 width-24 pair leaf record.
///
/// For single-output leaves (deposits and withdrawals), `second` is all zeroes
/// and `second_occupied` is `false`. For two-output private transfers,
/// `second_occupied` is `true`. Under `V2-PIN-5`, zero commitments are valid
/// in either slot.
mod serde_hex40 {
    use super::{hex_decode_fixed, hex_encode};
    use serde::{Deserializer, Serializer};

    pub fn serialize<S>(bytes: &[u8; 40], ser: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        ser.serialize_str(&hex_encode(bytes))
    }

    pub fn deserialize<'de, D>(de: D) -> Result<[u8; 40], D::Error>
    where
        D: Deserializer<'de>,
    {
        let s: String = serde::Deserialize::deserialize(de)?;
        hex_decode_fixed::<40>(&s).map_err(serde::de::Error::custom)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedPairLeafV2 {
    pub lane_id: u8,
    pub leaf_index: u64,
    #[serde(with = "serde_hex40")]
    pub first: [u8; POSEIDON24_DIGEST_BYTES],
    #[serde(with = "serde_hex40")]
    pub second: [u8; POSEIDON24_DIGEST_BYTES],
    pub second_occupied: bool,
    #[serde(with = "serde_hex40")]
    pub leaf_digest: [u8; POSEIDON24_DIGEST_BYTES],
    pub slot: u64,
    pub is_deposit: bool,
    pub is_withdrawal: bool,
}

impl IndexedPairLeafV2 {
    pub fn from_single(
        lane_id: u8,
        leaf_index: u64,
        first: Digest24,
        slot: u64,
        is_deposit: bool,
        is_withdrawal: bool,
    ) -> Self {
        let zero = [aspis_core::field::M31::ZERO; 10];
        let digest = pair_leaf_compress_24(&first, &zero, false);
        Self {
            lane_id,
            leaf_index,
            first: encode_digest24_canonical(&first),
            second: encode_digest24_canonical(&zero),
            second_occupied: false,
            leaf_digest: encode_digest24_canonical(&digest),
            slot,
            is_deposit,
            is_withdrawal,
        }
    }

    pub fn from_pair(
        lane_id: u8,
        leaf_index: u64,
        first: Digest24,
        second: Digest24,
        slot: u64,
    ) -> Self {
        let digest = pair_leaf_compress_24(&first, &second, true);
        Self {
            lane_id,
            leaf_index,
            first: encode_digest24_canonical(&first),
            second: encode_digest24_canonical(&second),
            second_occupied: true,
            leaf_digest: encode_digest24_canonical(&digest),
            slot,
            is_deposit: false,
            is_withdrawal: false,
        }
    }

    pub fn recompute_leaf_digest(&self) -> Result<Digest24, IndexerError> {
        let first =
            decode_digest24_canonical(&self.first).map_err(|_| IndexerError::NonCanonicalDigest)?;
        let second =
            decode_digest24_canonical(&self.second).map_err(|_| IndexerError::NonCanonicalDigest)?;
        if !self.second_occupied && self.second != [0u8; POSEIDON24_DIGEST_BYTES] {
            return Err(IndexerError::InvalidInstruction(
                "unoccupied second slot must be zero".into(),
            ));
        }
        Ok(pair_leaf_compress_24(&first, &second, self.second_occupied))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedDepositV2 {
    pub signature: String,
    pub slot: u64,
    pub lane_id: u8,
    pub leaf_index: u64,
    pub owner_key_hex: String,
    pub amount: u32,
    pub salt_hex: String,
    pub commitment_hex: String,
    pub leaf_digest_hex: String,
    pub encrypted_payload_hex: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedSpendV2 {
    pub signature: String,
    pub slot: u64,
    pub is_withdrawal: bool,
    pub output_lane: u8,
    pub leaf_index: u64,
    pub anchor_sequence: u64,
    pub nullifier_hex: String,
    pub recipient_commitment_hex: Option<String>,
    pub change_commitment_hex: String,
    pub second_occupied: bool,
    pub leaf_digest_hex: String,
    pub fee_amount: u32,
    pub withdrawal_amount: Option<u32>,
    pub delivery_digest_hex: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedCheckpointV2 {
    pub sequence: u64,
    pub global_root_hex: String,
    pub lane_sequences: [u64; LANE_COUNT_24],
    pub bump: u8,
    pub slot: u64,
    pub signature: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedNullifierMarkerV2 {
    pub nullifier_hex: String,
    pub marker_address: String,
    pub slot: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedRootPageV2 {
    pub lane_id: u8,
    pub page_number: u64,
    pub first_sequence: u64,
    pub filled: u64,
    pub roots_hex: Vec<String>,
}

impl IndexedRootPageV2 {
    pub fn contains_sequence(&self, seq: u64) -> Option<&str> {
        let cap = ROOT_PAGE_24_CAPACITY as u64;
        if seq < self.first_sequence || seq >= self.first_sequence.saturating_add(cap) {
            return None;
        }
        let offset = (seq - self.first_sequence) as usize;
        if (offset as u64) >= self.filled {
            return None;
        }
        self.roots_hex.get(offset).map(String::as_str)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedCarrierRecordV2 {
    pub signature: String,
    pub slot: u64,
    pub lane_id: u8,
    pub leaf_index: u64,
    pub note_index: u64,
    pub is_withdrawal: bool,
    pub delivery_digest_hex: String,
    pub carrier_len: usize,
    pub skipped_reason: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexerConfigV2 {
    pub pool: String,
    pub master: String,
    pub mint: String,
    pub domain_hex: String,
    pub asset_id: u32,
    pub creation_signature: Option<String>,
}

/// Complete wallet-rescan bundle compatible with `v2-browser-wallet`'s `flow_balance`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WalletRescanBundleV2 {
    pub magic: String,
    pub version: u32,
    pub commitment: String,
    pub pool: String,
    pub master: String,
    pub asset_id: u32,
    pub last_finalized_slot: u64,
    pub lane_counts: [u64; LANE_COUNT_24],
    pub lane_roots_hex: [String; LANE_COUNT_24],
    pub checkpoints: Vec<IndexedCheckpointV2>,
    pub marker_count: usize,
    pub transactions: Vec<Value>,
    pub accounts_snapshot: Vec<Value>,
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub fn hex_decode(s: &str) -> Result<Vec<u8>, IndexerError> {
    if s.len() % 2 != 0 {
        return Err(IndexerError::InvalidInstruction("odd hex length".into()));
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    for chunk in s.as_bytes().chunks_exact(2) {
        let pair = std::str::from_utf8(chunk)
            .map_err(|_| IndexerError::InvalidInstruction("non-utf8 hex".into()))?;
        let byte = u8::from_str_radix(pair, 16)
            .map_err(|_| IndexerError::InvalidInstruction("invalid hex byte".into()))?;
        out.push(byte);
    }
    Ok(out)
}

pub fn hex_decode_fixed<const N: usize>(s: &str) -> Result<[u8; N], IndexerError> {
    hex_decode(s)?
        .try_into()
        .map_err(|_| IndexerError::InvalidInstruction(format!("expected {N} hex bytes")))
}
