#![allow(dead_code, unused_imports)]
//! Self-contained width-24 (10-limb, 40-byte digest) statement, tree, account,
//! request, and return-data codecs for the Aspis V2 quintic protocol.

use alloc::vec::Vec;
use aspis_core::field::{M31, P};
use crate::poseidon24::{
    decode_digest24_canonical, digest24_canonical, encode_digest24_canonical,
    merkle_node_compress_24, pair_leaf_compress_24, Digest24, PAIR_EMPTY_ROOTS_24,
    POSEIDON24_DIGEST_BYTES,
};
use crate::VALUE_LIMIT;

pub const TREE_DEPTH_24: usize = 20;
pub const PAIR_CAPACITY_24: u64 = 1u64 << TREE_DEPTH_24;
pub const LANE_COUNT_24: usize = 8;

/// Incremental Merkle tree state with 10-limb (40-byte) digests:
/// 8 (next_leaf_index) + 40 (root) + 20 * 40 (frontier) = 848 bytes.
pub const TREE_STATE_24_BYTES: usize = 8 + POSEIDON24_DIGEST_BYTES * (1 + TREE_DEPTH_24);

/// Lane account layout: 80-byte header + 848-byte tree = 928 bytes.
pub const LANE_HEADER_24_BYTES: usize = 80;
pub const LANE_ACCOUNT_24_BYTES: usize = LANE_HEADER_24_BYTES + TREE_STATE_24_BYTES;

/// Checkpoint account layout: 80-byte header + 40-byte global_root + 64-byte lane_seqs + 1 bump + 15 zero pad = 200 bytes.
pub const CHECKPOINT_ACCOUNT_24_BYTES: usize = 200;

/// Width-24 root-history page layout: 64-byte header + 128 * 40-byte roots = 5,184 bytes (< 10 KiB).
pub const ROOT_PAGE_24_MAGIC: [u8; 4] = *b"ASP2";
pub const ROOT_PAGE_24_VERSION: u8 = 3;
pub const ROOT_PAGE_24_CAPACITY_LOG2: u8 = 7;
pub const ROOT_PAGE_24_CAPACITY: usize = 1 << ROOT_PAGE_24_CAPACITY_LOG2;
pub const ROOT_PAGE_24_DIGEST_VER: u8 = 24;
pub const ROOT_PAGE_24_HEADER_BYTES: usize = 64;
pub const ROOT_PAGE_24_ACCOUNT_BYTES: usize =
    ROOT_PAGE_24_HEADER_BYTES + POSEIDON24_DIGEST_BYTES * ROOT_PAGE_24_CAPACITY;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootHistoryLocation24 {
    pub page_number: u64,
    pub slot: u16,
}

pub fn root_history_location_24(sequence: u64) -> RootHistoryLocation24 {
    RootHistoryLocation24 {
        page_number: sequence / (ROOT_PAGE_24_CAPACITY as u64),
        slot: (sequence % (ROOT_PAGE_24_CAPACITY as u64)) as u16,
    }
}

/// Payment statement layout (fixed 316 bytes for both transfer and withdrawal):
/// [0..8]   magic ("ASP24PT1" or "ASP24WD1")
/// [8..40]  pool ([u8; 32])
/// [40..72] deployment_domain ([u8; 32])
/// [72..80] anchor_sequence (u64)
/// [80..84] asset_id (M31 u32)
/// [84..124]  anchor_root (Digest24, 40 B)
/// [124..164] nullifier (Digest24, 40 B)
/// Transfer:
///   [164..204] recipient_commitment (Digest24, 40 B)
///   [204..244] change_commitment (Digest24, 40 B)
///   [244..248] fee_amount (u32)
///   [248..280] fee_payout_token_account ([u8; 32])
///   [280..312] delivery_digest ([u8; 32])
///   [312..316] expiry_slot (u32, little endian)
/// Withdrawal:
///   [164..168] amount (u32)
///   [168..200] destination_token_account ([u8; 32])
///   [200..204] zero pad (4 B)
///   [204..244] change_commitment (Digest24, 40 B)
///   [244..248] fee_amount (u32)
///   [248..280] fee_payout_token_account ([u8; 32])
///   [280..312] delivery_digest ([u8; 32])
///   [312..316] expiry_slot (u32, little endian)
pub const PAYMENT_STATEMENT_24_BYTES: usize = 316;
/// Default expiry window (V2-PIN-6): a wallet sets `expiry_slot = current slot + window`.
pub const DEFAULT_EXPIRY_WINDOW_SLOTS_24: u32 = 150;
/// `expiry_slot` for a payment that never expires (tests and fixtures only).
pub const EXPIRY_SLOT_NEVER_24: u32 = u32::MAX;

/// `current_slot + window`, saturating at `u32::MAX`.
pub fn expiry_slot_after_24(current_slot: u64, window_slots: u32) -> u32 {
    let end = current_slot.saturating_add(window_slots as u64);
    if end > u32::MAX as u64 { u32::MAX } else { end as u32 }
}
pub const MAGIC_TRANSFER_24: &[u8; 8] = b"ASP24PT1";
pub const MAGIC_WITHDRAWAL_24: &[u8; 8] = b"ASP24WD1";
pub const MAGIC_LANE_24: &[u8; 8] = b"ASPF24L1";
pub const LANE_ACCOUNT_24_VERSION: u8 = 3;
pub const MAGIC_CHECKPOINT_24: &[u8; 8] = b"ASPF24C3";
pub const CHECKPOINT_ACCOUNT_24_VERSION: u8 = 3;
pub const MAGIC_REQUEST_24: &[u8; 8] = b"ASQ24V01";
pub const MAGIC_RESULT_24: &[u8; 8] = b"ASR24V01";

/// Compact CPI request (ASQ24): 8 (magic) + 32 (profile) + 32 (release) + 32 (pool)
/// + 1 (output_lane) + 8 (checkpoint_seq) + 316 (payment) = 429 bytes.
pub const TERMINAL_REQUEST_24_BYTES: usize = 8 + 32 + 32 + 32 + 1 + 8 + PAYMENT_STATEMENT_24_BYTES;

/// Compact CPI return data (ASR24, <= 1,024-byte Solana MAX_RETURN_DATA limit):
/// 8 (magic) + 32 (binding_hash) + 848 (afterstate: next_pair_index + next_root + 20 frontier) = 888 bytes.
pub const TERMINAL_RESULT_24_BYTES: usize = 8 + 32 + TREE_STATE_24_BYTES;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IncrementalMerkleTree24 {
    pub next_leaf_index: u64,
    pub root: Digest24,
    pub frontier: [Digest24; TREE_DEPTH_24],
}

impl IncrementalMerkleTree24 {
    pub fn empty() -> Self {
        Self {
            next_leaf_index: 0,
            root: PAIR_EMPTY_ROOTS_24[TREE_DEPTH_24],
            frontier: core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]),
        }
    }

    pub fn validate(&self) -> Result<(), ()> {
        if self.next_leaf_index > PAIR_CAPACITY_24 || !digest24_canonical(&self.root) {
            return Err(());
        }
        let mut l = 0;
        while l < TREE_DEPTH_24 {
            if !digest24_canonical(&self.frontier[l]) {
                return Err(());
            }
            if ((self.next_leaf_index >> (l as u32)) & 1) == 0
                && self.frontier[l] != PAIR_EMPTY_ROOTS_24[l]
            {
                return Err(());
            }
            l += 1;
        }
        if self.next_leaf_index == 0 && self.root != PAIR_EMPTY_ROOTS_24[TREE_DEPTH_24] {
            return Err(());
        }
        Ok(())
    }

    pub fn append_one(&self, leaf: Digest24) -> Result<(Self, u64), ()> {
        if self.next_leaf_index >= PAIR_CAPACITY_24 || !digest24_canonical(&leaf) {
            return Err(());
        }
        let index = self.next_leaf_index;
        let mut frontier = self.frontier;
        let mut current = leaf;
        let mut carry_set = false;
        let mut level = 0;
        while level < TREE_DEPTH_24 {
            if ((index >> (level as u32)) & 1) == 0 {
                if !carry_set {
                    frontier[level] = current;
                    carry_set = true;
                }
                current = merkle_node_compress_24(&current, &PAIR_EMPTY_ROOTS_24[level]);
            } else {
                if !carry_set {
                    frontier[level] = PAIR_EMPTY_ROOTS_24[level];
                }
                current = merkle_node_compress_24(&self.frontier[level], &current);
            }
            level += 1;
        }
        Ok((
            Self {
                next_leaf_index: index + 1,
                root: current,
                frontier,
            },
            index,
        ))
    }

    pub fn encode(&self) -> [u8; TREE_STATE_24_BYTES] {
        let mut out = [0u8; TREE_STATE_24_BYTES];
        out[0..8].copy_from_slice(&self.next_leaf_index.to_le_bytes());
        out[8..48].copy_from_slice(&encode_digest24_canonical(&self.root));
        let mut l = 0;
        while l < TREE_DEPTH_24 {
            let s = 48 + 40 * l;
            out[s..s + 40].copy_from_slice(&encode_digest24_canonical(&self.frontier[l]));
            l += 1;
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != TREE_STATE_24_BYTES {
            return Err(());
        }
        let next_leaf_index = u64::from_le_bytes(bytes[0..8].try_into().map_err(|_| ())?);
        let root = decode_digest24_canonical(bytes[8..48].try_into().map_err(|_| ())?)?;
        let frontier = decode_frontier(bytes)?;
        let tree = Self {
            next_leaf_index,
            root,
            frontier,
        };
        tree.validate()?;
        Ok(tree)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestLaneState24 {
    pub master: [u8; 32],
    pub lane_id: u8,
    pub bump: u8,
    pub tree: IncrementalMerkleTree24,
}

impl PairForestLaneState24 {
    pub fn encode(&self) -> [u8; LANE_ACCOUNT_24_BYTES] {
        let mut out = [0u8; LANE_ACCOUNT_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_LANE_24);
        out[8] = LANE_ACCOUNT_24_VERSION;
        out[9] = self.lane_id;
        out[10] = self.bump;
        out[40..72].copy_from_slice(&self.master);
        out[LANE_HEADER_24_BYTES..].copy_from_slice(&self.tree.encode());
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != LANE_ACCOUNT_24_BYTES
            || &bytes[0..8] != MAGIC_LANE_24
            || bytes[8] != LANE_ACCOUNT_24_VERSION
            || bytes[11..40] != [0u8; 29]
            || bytes[72..80] != [0u8; 8]
        {
            return Err(());
        }
        let lane_id = bytes[9];
        let bump = bytes[10];
        if usize::from(lane_id) >= LANE_COUNT_24 {
            return Err(());
        }
        let master: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        if master == [0u8; 32] {
            return Err(());
        }
        let tree = IncrementalMerkleTree24::decode(&bytes[LANE_HEADER_24_BYTES..])?;
        Ok(Self {
            master,
            lane_id,
            bump,
            tree,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestCheckpoint24 {
    pub master: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub sequence: u64,
    pub global_root: Digest24,
    pub lane_sequences: [u64; LANE_COUNT_24],
    pub bump: u8,
}

impl PairForestCheckpoint24 {
    pub fn encode(&self) -> [u8; CHECKPOINT_ACCOUNT_24_BYTES] {
        let mut out = [0u8; CHECKPOINT_ACCOUNT_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_CHECKPOINT_24);
        out[8..40].copy_from_slice(&self.master);
        out[40..72].copy_from_slice(&self.deployment_domain);
        out[72..80].copy_from_slice(&self.sequence.to_le_bytes());
        out[80..120].copy_from_slice(&encode_digest24_canonical(&self.global_root));
        let mut i = 0;
        while i < LANE_COUNT_24 {
            let s = 120 + 8 * i;
            out[s..s + 8].copy_from_slice(&self.lane_sequences[i].to_le_bytes());
            i += 1;
        }
        out[184] = self.bump;
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != CHECKPOINT_ACCOUNT_24_BYTES
            || &bytes[0..8] != MAGIC_CHECKPOINT_24
            || bytes[185..200] != [0u8; 15]
        {
            return Err(());
        }
        let master: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let deployment_domain: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        if master == [0u8; 32] || deployment_domain == [0u8; 32] {
            return Err(());
        }
        let sequence = u64::from_le_bytes(bytes[72..80].try_into().map_err(|_| ())?);
        let global_root = decode_digest24_canonical(bytes[80..120].try_into().map_err(|_| ())?)?;
        let lane_sequences = decode_lane_sequences(bytes)?;
        let bump = bytes[184];
        Ok(Self {
            master,
            deployment_domain,
            sequence,
            global_root,
            lane_sequences,
            bump,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrivateTransferPublic24 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub anchor_sequence: u64,
    pub anchor_root: Digest24,
    pub nullifier: Digest24,
    pub asset_id: M31,
    pub recipient_commitment: Digest24,
    pub change_commitment: Digest24,
    pub fee_amount: u32,
    pub fee_payout_token_account: [u8; 32],
    pub delivery_digest: [u8; 32],
    pub expiry_slot: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WithdrawalPublic24 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub anchor_sequence: u64,
    pub anchor_root: Digest24,
    pub nullifier: Digest24,
    pub asset_id: M31,
    pub amount: u32,
    pub destination_token_account: [u8; 32],
    pub change_commitment: Digest24,
    pub fee_amount: u32,
    pub fee_payout_token_account: [u8; 32],
    pub delivery_digest: [u8; 32],
    pub expiry_slot: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PaymentPublic24 {
    PrivateTransfer(PrivateTransferPublic24),
    Withdrawal(WithdrawalPublic24),
}

impl PaymentPublic24 {
    pub fn validate(&self) -> Result<(), ()> {
        match *self {
            Self::PrivateTransfer(p) => {
                if p.pool == [0u8; 32]
                    || p.deployment_domain == [0u8; 32]
                    || p.asset_id.0 >= P
                    || !digest24_canonical(&p.anchor_root)
                    || !digest24_canonical(&p.nullifier)
                    || !digest24_canonical(&p.recipient_commitment)
                    || !digest24_canonical(&p.change_commitment)
                    || p.fee_amount >= VALUE_LIMIT
                    || (p.fee_amount == 0) != (p.fee_payout_token_account == [0u8; 32])
                {
                    return Err(());
                }
                Ok(())
            }
            Self::Withdrawal(p) => {
                if p.pool == [0u8; 32]
                    || p.deployment_domain == [0u8; 32]
                    || p.asset_id.0 >= P
                    || p.amount == 0
                    || p.amount >= VALUE_LIMIT
                    || p.destination_token_account == [0u8; 32]
                    || !digest24_canonical(&p.anchor_root)
                    || !digest24_canonical(&p.nullifier)
                    || !digest24_canonical(&p.change_commitment)
                    || p.fee_amount >= VALUE_LIMIT
                    || (p.fee_amount == 0) != (p.fee_payout_token_account == [0u8; 32])
                {
                    return Err(());
                }
                Ok(())
            }
        }
    }

    pub fn encode(&self) -> Result<[u8; PAYMENT_STATEMENT_24_BYTES], ()> {
        self.validate()?;
        let mut out = [0u8; PAYMENT_STATEMENT_24_BYTES];
        match *self {
            Self::PrivateTransfer(p) => {
                out[0..8].copy_from_slice(MAGIC_TRANSFER_24);
                out[8..40].copy_from_slice(&p.pool);
                out[40..72].copy_from_slice(&p.deployment_domain);
                out[72..80].copy_from_slice(&p.anchor_sequence.to_le_bytes());
                out[80..84].copy_from_slice(&p.asset_id.0.to_le_bytes());
                out[84..124].copy_from_slice(&encode_digest24_canonical(&p.anchor_root));
                out[124..164].copy_from_slice(&encode_digest24_canonical(&p.nullifier));
                out[164..204].copy_from_slice(&encode_digest24_canonical(&p.recipient_commitment));
                out[204..244].copy_from_slice(&encode_digest24_canonical(&p.change_commitment));
                out[244..248].copy_from_slice(&p.fee_amount.to_le_bytes());
                out[248..280].copy_from_slice(&p.fee_payout_token_account);
                out[280..312].copy_from_slice(&p.delivery_digest);
                out[312..316].copy_from_slice(&p.expiry_slot.to_le_bytes());
            }
            Self::Withdrawal(p) => {
                out[0..8].copy_from_slice(MAGIC_WITHDRAWAL_24);
                out[8..40].copy_from_slice(&p.pool);
                out[40..72].copy_from_slice(&p.deployment_domain);
                out[72..80].copy_from_slice(&p.anchor_sequence.to_le_bytes());
                out[80..84].copy_from_slice(&p.asset_id.0.to_le_bytes());
                out[84..124].copy_from_slice(&encode_digest24_canonical(&p.anchor_root));
                out[124..164].copy_from_slice(&encode_digest24_canonical(&p.nullifier));
                out[164..168].copy_from_slice(&p.amount.to_le_bytes());
                out[168..200].copy_from_slice(&p.destination_token_account);
                out[204..244].copy_from_slice(&encode_digest24_canonical(&p.change_commitment));
                out[244..248].copy_from_slice(&p.fee_amount.to_le_bytes());
                out[248..280].copy_from_slice(&p.fee_payout_token_account);
                out[280..312].copy_from_slice(&p.delivery_digest);
                out[312..316].copy_from_slice(&p.expiry_slot.to_le_bytes());
            }
        }
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != PAYMENT_STATEMENT_24_BYTES {
            return Err(());
        }
        let pool: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let deployment_domain: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        let anchor_sequence = u64::from_le_bytes(bytes[72..80].try_into().map_err(|_| ())?);
        let asset_raw = u32::from_le_bytes(bytes[80..84].try_into().map_err(|_| ())?);
        if asset_raw >= P {
            return Err(());
        }
        let asset_id = M31(asset_raw);
        let anchor_root = decode_digest24_canonical(bytes[84..124].try_into().map_err(|_| ())?)?;
        let nullifier = decode_digest24_canonical(bytes[124..164].try_into().map_err(|_| ())?)?;
        let change_commitment = decode_digest24_canonical(bytes[204..244].try_into().map_err(|_| ())?)?;
        let fee_amount = u32::from_le_bytes(bytes[244..248].try_into().map_err(|_| ())?);
        let fee_payout_token_account: [u8; 32] = bytes[248..280].try_into().map_err(|_| ())?;
        let delivery_digest: [u8; 32] = bytes[280..312].try_into().map_err(|_| ())?;
        let expiry_slot = u32::from_le_bytes(bytes[312..316].try_into().map_err(|_| ())?);
        let val = if &bytes[0..8] == MAGIC_TRANSFER_24 {
            let recipient_commitment =
                decode_digest24_canonical(bytes[164..204].try_into().map_err(|_| ())?)?;
            Self::PrivateTransfer(PrivateTransferPublic24 {
                pool,
                deployment_domain,
                anchor_sequence,
                anchor_root,
                nullifier,
                asset_id,
                recipient_commitment,
                change_commitment,
                fee_amount,
                fee_payout_token_account,
                delivery_digest,
                expiry_slot,
            })
        } else if &bytes[0..8] == MAGIC_WITHDRAWAL_24 {
            if bytes[200..204] != [0u8; 4] {
                return Err(());
            }
            let amount = u32::from_le_bytes(bytes[164..168].try_into().map_err(|_| ())?);
            let destination_token_account: [u8; 32] = bytes[168..200].try_into().map_err(|_| ())?;
            Self::Withdrawal(WithdrawalPublic24 {
                pool,
                deployment_domain,
                anchor_sequence,
                anchor_root,
                nullifier,
                asset_id,
                amount,
                destination_token_account,
                change_commitment,
                fee_amount,
                fee_payout_token_account,
                delivery_digest,
                expiry_slot,
            })
        } else {
            return Err(());
        };
        val.validate()?;
        Ok(val)
    }

    pub fn pool(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.pool, Self::Withdrawal(p) => p.pool }
    }
    pub fn deployment_domain(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.deployment_domain, Self::Withdrawal(p) => p.deployment_domain }
    }
    pub fn anchor_sequence(&self) -> u64 {
        match *self { Self::PrivateTransfer(p) => p.anchor_sequence, Self::Withdrawal(p) => p.anchor_sequence }
    }
    pub fn anchor_root(&self) -> Digest24 {
        match *self { Self::PrivateTransfer(p) => p.anchor_root, Self::Withdrawal(p) => p.anchor_root }
    }
    pub fn nullifier(&self) -> Digest24 {
        match *self { Self::PrivateTransfer(p) => p.nullifier, Self::Withdrawal(p) => p.nullifier }
    }
    pub fn asset_id(&self) -> M31 {
        match *self { Self::PrivateTransfer(p) => p.asset_id, Self::Withdrawal(p) => p.asset_id }
    }
    pub fn fee_amount(&self) -> u32 {
        match *self { Self::PrivateTransfer(p) => p.fee_amount, Self::Withdrawal(p) => p.fee_amount }
    }
    pub fn fee_payout_token_account(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.fee_payout_token_account, Self::Withdrawal(p) => p.fee_payout_token_account }
    }
    pub fn delivery_digest(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.delivery_digest, Self::Withdrawal(p) => p.delivery_digest }
    }
    pub fn expiry_slot(&self) -> u32 {
        match *self { Self::PrivateTransfer(p) => p.expiry_slot, Self::Withdrawal(p) => p.expiry_slot }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairLiveSnapshot24 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub sequence: u64,
    pub next_pair_index: u64,
    pub current_root: Digest24,
    pub frontier: [Digest24; TREE_DEPTH_24],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairVerifiedAfterstate24 {
    pub next_pair_index: u64,
    pub next_root: Digest24,
    pub next_frontier: [Digest24; TREE_DEPTH_24],
}

impl PairVerifiedAfterstate24 {
    pub fn encode(&self) -> [u8; TREE_STATE_24_BYTES] {
        IncrementalMerkleTree24 {
            next_leaf_index: self.next_pair_index,
            root: self.next_root,
            frontier: self.next_frontier,
        }
        .encode()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        let tree = IncrementalMerkleTree24::decode(bytes)?;
        Ok(Self {
            next_pair_index: tree.next_leaf_index,
            next_root: tree.root,
            next_frontier: tree.frontier,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairLatePublicStatement24 {
    pub live_snapshot: PairLiveSnapshot24,
    pub candidate_afterstate: PairVerifiedAfterstate24,
    pub output_lane: u8,
    pub checkpoint_sequence: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestTerminalStatement24 {
    pub payment: PaymentPublic24,
    pub transition: PairLatePublicStatement24,
}

impl PairForestTerminalStatement24 {
    pub fn validate(&self) -> Result<(), ()> {
        self.payment.validate()?;
        let lane = pair_forest_output_lane_24(&self.payment.nullifier())?;
        let live = &self.transition.live_snapshot;
        let after = &self.transition.candidate_afterstate;
        if self.transition.output_lane != lane
            || self.payment.anchor_sequence() != self.transition.checkpoint_sequence
            || self.payment.pool() != live.pool
            || self.payment.deployment_domain() != live.deployment_domain
            || live.sequence != live.next_pair_index
            || live.next_pair_index >= PAIR_CAPACITY_24
            || live.next_pair_index.checked_add(1) != Some(after.next_pair_index)
        {
            return Err(());
        }
        IncrementalMerkleTree24 {
            next_leaf_index: live.next_pair_index,
            root: live.current_root,
            frontier: live.frontier,
        }
        .validate()?;
        IncrementalMerkleTree24 {
            next_leaf_index: after.next_pair_index,
            root: after.next_root,
            frontier: after.next_frontier,
        }
        .validate()?;
        Ok(())
    }

    pub fn encode_public_bytes(&self) -> Result<Vec<u8>, ()> {
        let pay = self.payment.encode()?;
        let live_tree = IncrementalMerkleTree24 {
            next_leaf_index: self.transition.live_snapshot.next_pair_index,
            root: self.transition.live_snapshot.current_root,
            frontier: self.transition.live_snapshot.frontier,
        }
        .encode();
        let after = self.transition.candidate_afterstate.encode();
        let mut out = Vec::with_capacity(8 + PAYMENT_STATEMENT_24_BYTES + 1 + 8 + 8 + 2 * TREE_STATE_24_BYTES);
        out.extend_from_slice(b"ASF24V01");
        out.extend_from_slice(&pay);
        out.push(self.transition.output_lane);
        out.extend_from_slice(&self.transition.checkpoint_sequence.to_le_bytes());
        out.extend_from_slice(&self.transition.live_snapshot.sequence.to_le_bytes());
        out.extend_from_slice(&live_tree);
        out.extend_from_slice(&after);
        Ok(out)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestTerminalRequest24 {
    pub verifier_profile: [u8; 32],
    pub verifier_release: [u8; 32],
    pub pool: [u8; 32],
    pub output_lane: u8,
    pub checkpoint_sequence: u64,
    pub payment: PaymentPublic24,
}

impl PairForestTerminalRequest24 {
    pub fn encode(&self) -> Result<[u8; TERMINAL_REQUEST_24_BYTES], ()> {
        let pay = self.payment.encode()?;
        let mut out = [0u8; TERMINAL_REQUEST_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_REQUEST_24);
        out[8..40].copy_from_slice(&self.verifier_profile);
        out[40..72].copy_from_slice(&self.verifier_release);
        out[72..104].copy_from_slice(&self.pool);
        out[104] = self.output_lane;
        out[105..113].copy_from_slice(&self.checkpoint_sequence.to_le_bytes());
        out[113..113 + PAYMENT_STATEMENT_24_BYTES].copy_from_slice(&pay);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != TERMINAL_REQUEST_24_BYTES || &bytes[0..8] != MAGIC_REQUEST_24 {
            return Err(());
        }
        let verifier_profile: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let verifier_release: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        let pool: [u8; 32] = bytes[72..104].try_into().map_err(|_| ())?;
        let output_lane = bytes[104];
        if usize::from(output_lane) >= LANE_COUNT_24 {
            return Err(());
        }
        let checkpoint_sequence = u64::from_le_bytes(bytes[105..113].try_into().map_err(|_| ())?);
        let payment = PaymentPublic24::decode(&bytes[113..113 + PAYMENT_STATEMENT_24_BYTES])?;
        Ok(Self {
            verifier_profile,
            verifier_release,
            pool,
            output_lane,
            checkpoint_sequence,
            payment,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestTerminalResult24 {
    pub binding_hash: [u8; 32],
    pub afterstate: PairVerifiedAfterstate24,
}

impl PairForestTerminalResult24 {
    pub fn encode(&self) -> [u8; TERMINAL_RESULT_24_BYTES] {
        let mut out = [0u8; TERMINAL_RESULT_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_RESULT_24);
        out[8..40].copy_from_slice(&self.binding_hash);
        out[40..40 + TREE_STATE_24_BYTES].copy_from_slice(&self.afterstate.encode());
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != TERMINAL_RESULT_24_BYTES || &bytes[0..8] != MAGIC_RESULT_24 {
            return Err(());
        }
        let binding_hash: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let afterstate = PairVerifiedAfterstate24::decode(&bytes[40..40 + TREE_STATE_24_BYTES])?;
        Ok(Self {
            binding_hash,
            afterstate,
        })
    }
}

/// Compute the 32-byte SHA-256 binding hash for `ASR24` using any 32-byte hash function.
pub fn terminal_result_binding_hash_24<F: Fn(&[&[u8]]) -> [u8; 32]>(
    hash: F,
    profile: &[u8; 32],
    release: &[u8; 32],
    pool: &[u8; 32],
    domain: &[u8; 32],
    output_lane: u8,
    checkpoint_sequence: u64,
    live_sequence: u64,
    payment_bytes: &[u8; PAYMENT_STATEMENT_24_BYTES],
) -> [u8; 32] {
    hash(&[
        b"ASPIS:V2:F5W24:ASR24-BINDING",
        profile,
        release,
        pool,
        domain,
        &[output_lane],
        &checkpoint_sequence.to_le_bytes(),
        &live_sequence.to_le_bytes(),
        payment_bytes,
    ])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairLeafWitness24 {
    pub first_commitment: Digest24,
    pub second_occupied: M31,
    pub second_commitment: Digest24,
    pub second_occupancy_inverse: M31,
}

impl PairLeafWitness24 {
    pub fn single_output(first: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first) {
            return Err(());
        }
        Ok(Self {
            first_commitment: first,
            second_occupied: M31::ZERO,
            second_commitment: [M31::ZERO; 10],
            second_occupancy_inverse: M31::ZERO,
        })
    }

    pub fn two_outputs(first: Digest24, second: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first) || !digest24_canonical(&second) {
            return Err(());
        }
        Ok(Self {
            first_commitment: first,
            second_occupied: M31::ONE,
            second_commitment: second,
            second_occupancy_inverse: M31::ZERO,
        })
    }

    pub fn leaf_digest(&self) -> Digest24 {
        pair_leaf_compress_24(
            &self.first_commitment,
            &self.second_commitment,
            self.second_occupied != M31::ZERO,
        )
    }
}

#[inline]
fn m31_inv(a: M31) -> M31 {
    // a^(p-2) mod p, p - 2 = 2^31 - 3 = 0x7fff_fffd
    let mut base = a;
    let mut acc = M31::ONE;
    let mut e = P - 2;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc.mul(base);
        }
        base = base.mul(base);
        e >>= 1;
    }
    acc
}

pub fn pair_forest_deposit_lane_24(commitment: &Digest24) -> Result<u8, ()> {
    if !digest24_canonical(commitment) {
        return Err(());
    }
    Ok((commitment[0].0 as u8) & 7)
}

pub fn pair_forest_output_lane_24(nullifier: &Digest24) -> Result<u8, ()> {
    if !digest24_canonical(nullifier) {
        return Err(());
    }
    Ok((nullifier[0].0 as u8) & 7)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairInputNoteWitness24 {
    pub auth_secret: Digest24,
    pub nullifier_key: Digest24,
    pub value: u32,
    pub salt: Digest24,
    pub pair_leaf: PairLeafWitness24,
    pub selected_second: bool,
    pub membership_siblings: [Digest24; TREE_DEPTH_24],
    pub membership_index: u32,
    pub input_lane: u8,
    pub super_root_siblings: [Digest24; 3],
}

/// Faerie Gold output note witness (`FAERIE-V2.md` §2.2): salts are derived in-circuit
/// from the nullifier sponge capacity lanes and are no longer free witness inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutputNoteWitness24 {
    pub owner_key: Digest24,
    pub value: u32,
}

#[inline(always)]
fn decode_lane_sequences(bytes: &[u8]) -> Result<[u64; LANE_COUNT_24], ()> {
        let mut lane_sequences = [0u64; LANE_COUNT_24];
        let mut i = 0;
        while i < LANE_COUNT_24 {
            let s = 120 + 8 * i;
            let mut raw = [0; 8];
            raw.copy_from_slice(&bytes[s..s + 8]);
            lane_sequences[i] = u64::from_le_bytes(raw);
            i += 1;
        }
        Ok(lane_sequences)
}

#[inline(always)]
fn decode_frontier(bytes: &[u8]) -> Result<[Digest24; TREE_DEPTH_24], ()> {
        let mut frontier = [[M31::ZERO; 10]; TREE_DEPTH_24];
        let mut l = 0;
        while l < TREE_DEPTH_24 {
            let s = 48 + 40 * l;
            let mut raw = [0; 40];
            raw.copy_from_slice(&bytes[s..s + 40]);
            match decode_digest24_canonical(&raw) {
                Ok(d) => frontier[l] = d,
                Err(()) => break,
            }
            l += 1;
        }
        if l != TREE_DEPTH_24 { return Err(()); }
        Ok(frontier)
}
