//! Transactional width-24 finalised indexer state, Option B3 lane trees,
//! checkpoint/root-page/marker reconciliation, and checksummed atomic storage.

use crate::decoder::{
    decode_authenticated_checkpoint_v2, decode_authenticated_lane_v2,
    decode_authenticated_marker_v2, decode_authenticated_root_page_v2, decode_base64_exact,
    decode_finalized_pool_tx, DecodedPoolIxV2,
};
use crate::types::{
    hex_decode_fixed, hex_encode, IndexedCarrierRecordV2, IndexedCheckpointV2, IndexedDepositV2,
    IndexedNullifierMarkerV2, IndexedPairLeafV2, IndexedRootPageV2, IndexedSpendV2,
    IndexerConfigV2, IndexerError, RpcCommitmentV2, WalletRescanBundleV2,
    INDEXER_CHECKSUM_DOMAIN, INDEXER_STATE_MAGIC, INDEXER_STATE_VERSION,
};
use aspis_pool::pair_forest_w24::NULLIFIER_MARKER_24_BYTES;
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, PairForestCheckpoint24, PairForestLaneState24, PaymentPublic24,
    CHECKPOINT_ACCOUNT_24_BYTES, LANE_ACCOUNT_24_BYTES, LANE_COUNT_24, ROOT_PAGE_24_ACCOUNT_BYTES,
};
use aspis_statement::poseidon24::{
    decode_digest24_canonical, derive_deposit_salt_24, encode_digest24_canonical,
    note_commitment_24, pair_forest_global_root_24, Digest24, POSEIDON24_DIGEST_BYTES,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest as _, Sha256};
use solana_program::pubkey::Pubkey;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;
use std::str::FromStr;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct IndexerStateV2 {
    pub magic: String,
    pub version: u32,
    pub config: IndexerConfigV2,
    pub last_finalized_slot: u64,
    pub seen_signatures: BTreeSet<String>,
    pub lane_counts: [u64; LANE_COUNT_24],
    pub lane_roots_hex: [String; LANE_COUNT_24],
    /// Historical root after each leaf index `k` (index 0 = empty root, index k = root after k leaves).
    pub lane_root_history_hex: [Vec<String>; LANE_COUNT_24],
    pub leaves: [Vec<IndexedPairLeafV2>; LANE_COUNT_24],
    pub deposits: Vec<IndexedDepositV2>,
    pub spends: Vec<IndexedSpendV2>,
    pub checkpoints: BTreeMap<u64, IndexedCheckpointV2>,
    pub markers: BTreeMap<String, IndexedNullifierMarkerV2>,
    /// Keyed by `lane_id * 1_000_000 + page_number` (or `String` `"<lane>:<page>"`).
    pub root_pages: BTreeMap<String, IndexedRootPageV2>,
    pub carriers: Vec<IndexedCarrierRecordV2>,
    pub raw_events_hex: Vec<String>,
    /// Finalized transactions preserved in exact execution order for wallet rescan.
    pub raw_transactions: Vec<Value>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct PersistedEnvelopeV2 {
    state: IndexerStateV2,
    checksum_sha256_hex: String,
}

impl IndexerStateV2 {
    pub fn new(config: IndexerConfigV2) -> Result<Self, IndexerError> {
        let _ = Pubkey::from_str(&config.pool)
            .map_err(|e| IndexerError::InvalidAccount(e.to_string()))?;
        let _ = Pubkey::from_str(&config.master)
            .map_err(|e| IndexerError::InvalidAccount(e.to_string()))?;
        let _ = Pubkey::from_str(&config.mint)
            .map_err(|e| IndexerError::InvalidAccount(e.to_string()))?;
        let _ = hex_decode_fixed::<32>(&config.domain_hex)?;

        let empty = IncrementalMerkleTree24::empty();
        let empty_root_hex = hex_encode(&encode_digest24_canonical(&empty.root));
        let lane_roots_hex = std::array::from_fn(|_| empty_root_hex.clone());
        let lane_root_history_hex = std::array::from_fn(|_| vec![empty_root_hex.clone()]);
        let leaves = std::array::from_fn(|_| Vec::new());

        Ok(Self {
            magic: INDEXER_STATE_MAGIC.to_owned(),
            version: INDEXER_STATE_VERSION,
            config,
            last_finalized_slot: 0,
            seen_signatures: BTreeSet::new(),
            lane_counts: [0u64; LANE_COUNT_24],
            lane_roots_hex,
            lane_root_history_hex,
            leaves,
            deposits: Vec::new(),
            spends: Vec::new(),
            checkpoints: BTreeMap::new(),
            markers: BTreeMap::new(),
            root_pages: BTreeMap::new(),
            carriers: Vec::new(),
            raw_events_hex: Vec::new(),
            raw_transactions: Vec::new(),
        })
    }

    pub fn pool_pubkey(&self) -> Result<Pubkey, IndexerError> {
        Pubkey::from_str(&self.config.pool)
            .map_err(|e| IndexerError::InvalidAccount(e.to_string()))
    }

    pub fn master_pubkey(&self) -> Result<Pubkey, IndexerError> {
        Pubkey::from_str(&self.config.master)
            .map_err(|e| IndexerError::InvalidAccount(e.to_string()))
    }

    pub fn domain_bytes(&self) -> Result<[u8; 32], IndexerError> {
        hex_decode_fixed::<32>(&self.config.domain_hex)
    }

    /// Reconstruct the live `IncrementalMerkleTree24` for one lane from indexed Option B3 leaves.
    pub fn rebuild_lane_tree(&self, lane_id: usize) -> Result<IncrementalMerkleTree24, IndexerError> {
        if lane_id >= LANE_COUNT_24 {
            return Err(IndexerError::InvalidAccount("lane out of range".into()));
        }
        let mut tree = IncrementalMerkleTree24::empty();
        for leaf in &self.leaves[lane_id] {
            let digest = leaf.recompute_leaf_digest()?;
            if encode_digest24_canonical(&digest) != leaf.leaf_digest {
                return Err(IndexerError::TreeError(format!(
                    "stored leaf digest mismatch in lane {lane_id} leaf {}",
                    leaf.leaf_index
                )));
            }
            let (next, _) = tree
                .append_one(digest)
                .map_err(|_| IndexerError::TreeError("append_one failed".into()))?;
            tree = next;
        }
        Ok(tree)
    }

    /// Apply one finalized transaction atomically. If any check fails, `self`
    /// remains bit-identical to its pre-call state.
    pub fn apply_finalized_tx(
        &mut self,
        tx: &Value,
        commitment: RpcCommitmentV2,
    ) -> Result<bool, IndexerError> {
        commitment.require_finalized()?;
        let pool = self.pool_pubkey()?;
        let master = self.master_pubkey()?;
        let domain = self.domain_bytes()?;

        let (sig, slot, decoded) =
            decode_finalized_pool_tx(tx, commitment, &pool, &master, &domain, &self.lane_counts)?;
        if self.seen_signatures.contains(&sig) {
            return Err(IndexerError::DuplicateSignature(sig));
        }
        if slot < self.last_finalized_slot {
            return Err(IndexerError::SlotRegression {
                prev: self.last_finalized_slot,
                got: slot,
            });
        }

        // Work on a clone for strict transactional rollback on any error.
        let mut next = self.clone();
        next.seen_signatures.insert(sig.clone());
        next.last_finalized_slot = slot;

        let mut had_pool_event = false;
        for ix in decoded {
            had_pool_event = true;
            match ix {
                DecodedPoolIxV2::Init { .. } => {}
                DecodedPoolIxV2::Deposit {
                    lane_id,
                    expected_leaf_index,
                    owner_key,
                    amount,
                    encrypted_payload,
                    raw_hex,
                    ..
                } => {
                    let lane = usize::from(lane_id);
                    let actual_idx = next.lane_counts[lane];
                    if expected_leaf_index != actual_idx {
                        return Err(IndexerError::StaleLeafIndex {
                            lane: lane_id,
                            expected: actual_idx,
                            got: expected_leaf_index,
                        });
                    }
                    let salt = derive_deposit_salt_24(lane_id, actual_idx);
                    let cm = note_commitment_24(
                        &owner_key,
                        amount,
                        aspis_core::field::M31(next.config.asset_id),
                        &salt,
                    );
                    let leaf =
                        IndexedPairLeafV2::from_single(lane_id, actual_idx, cm, slot, true, false);
                    let mut tree = next.rebuild_lane_tree(lane)?;
                    let leaf_digest = decode_digest24_canonical(&leaf.leaf_digest)
                        .map_err(|_| IndexerError::NonCanonicalDigest)?;
                    let (updated, _) = tree
                        .append_one(leaf_digest)
                        .map_err(|_| IndexerError::TreeError("deposit append".into()))?;
                    tree = updated;
                    let new_root_hex = hex_encode(&encode_digest24_canonical(&tree.root));
                    next.lane_counts[lane] = tree.next_leaf_index;
                    next.lane_roots_hex[lane] = new_root_hex.clone();
                    next.lane_root_history_hex[lane].push(new_root_hex);
                    next.leaves[lane].push(leaf);
                    next.deposits.push(IndexedDepositV2 {
                        signature: sig.clone(),
                        slot,
                        lane_id,
                        leaf_index: actual_idx,
                        owner_key_hex: hex_encode(&encode_digest24_canonical(&owner_key)),
                        amount,
                        salt_hex: hex_encode(&encode_digest24_canonical(&salt)),
                        commitment_hex: hex_encode(&encode_digest24_canonical(&cm)),
                        leaf_digest_hex: hex_encode(&leaf.leaf_digest),
                        encrypted_payload_hex: if encrypted_payload.is_empty() {
                            None
                        } else {
                            Some(hex_encode(&encrypted_payload))
                        },
                    });
                    next.raw_events_hex.push(raw_hex);
                }
                DecodedPoolIxV2::Checkpoint { .. } => {
                    // Checkpoints are verified and committed via `record_checkpoint_account`
                    // against the authenticated on-chain `ASPF24C3` account bytes.
                }
                DecodedPoolIxV2::TerminalSpend {
                    req,
                    output_lane,
                    is_withdrawal,
                    carrier_record,
                    raw_hex,
                } => {
                    let lane = usize::from(output_lane);
                    let actual_idx = next.lane_counts[lane];
                    let (anchor_seq, nf, rec_cm_opt, chg_cm, fee_amount, wd_amount, delivery_digest) =
                        match req.payment {
                            PaymentPublic24::PrivateTransfer(t) => (
                                t.anchor_sequence,
                                t.nullifier,
                                Some(t.recipient_commitment),
                                t.change_commitment,
                                t.fee_amount,
                                None,
                                t.delivery_digest,
                            ),
                            PaymentPublic24::Withdrawal(w) => (
                                w.anchor_sequence,
                                w.nullifier,
                                None,
                                w.change_commitment,
                                w.fee_amount,
                                Some(w.amount),
                                w.delivery_digest,
                            ),
                        };
                    let nf_hex = hex_encode(&encode_digest24_canonical(&nf));
                    if next.spends.iter().any(|s| s.nullifier_hex == nf_hex) {
                        return Err(IndexerError::DuplicateMarker);
                    }
                    let leaf = match rec_cm_opt {
                        Some(rec_cm) => {
                            IndexedPairLeafV2::from_pair(output_lane, actual_idx, rec_cm, chg_cm, slot)
                        }
                        None => IndexedPairLeafV2::from_single(
                            output_lane,
                            actual_idx,
                            chg_cm,
                            slot,
                            false,
                            true,
                        ),
                    };
                    let mut tree = next.rebuild_lane_tree(lane)?;
                    let leaf_digest = decode_digest24_canonical(&leaf.leaf_digest)
                        .map_err(|_| IndexerError::NonCanonicalDigest)?;
                    let (updated, _) = tree
                        .append_one(leaf_digest)
                        .map_err(|_| IndexerError::TreeError("spend append".into()))?;
                    tree = updated;
                    let new_root_hex = hex_encode(&encode_digest24_canonical(&tree.root));
                    next.lane_counts[lane] = tree.next_leaf_index;
                    next.lane_roots_hex[lane] = new_root_hex.clone();
                    next.lane_root_history_hex[lane].push(new_root_hex);
                    next.leaves[lane].push(leaf);
                    next.spends.push(IndexedSpendV2 {
                        signature: sig.clone(),
                        slot,
                        is_withdrawal,
                        output_lane,
                        leaf_index: actual_idx,
                        anchor_sequence: anchor_seq,
                        nullifier_hex: nf_hex,
                        recipient_commitment_hex: rec_cm_opt
                            .map(|c| hex_encode(&encode_digest24_canonical(&c))),
                        change_commitment_hex: hex_encode(&encode_digest24_canonical(&chg_cm)),
                        second_occupied: leaf.second_occupied,
                        leaf_digest_hex: hex_encode(&leaf.leaf_digest),
                        fee_amount,
                        withdrawal_amount: wd_amount,
                        delivery_digest_hex: hex_encode(&delivery_digest),
                    });
                    if let Some(c) = carrier_record {
                        next.carriers.push(c);
                    }
                    next.raw_events_hex.push(raw_hex);
                }
            }
        }

        if had_pool_event {
            next.raw_transactions.push(tx.clone());
        }
        *self = next;
        Ok(had_pool_event)
    }

    /// Authenticate and record one finalised `ASPF24C3` checkpoint account,
    /// verifying that its `global_root` equals the recomputed `Poseidon2-24`
    /// super-root of the indexed lane roots at `lane_sequences`.
    pub fn record_checkpoint_account(
        &mut self,
        pubkey: &Pubkey,
        owner: &Pubkey,
        raw: &[u8],
        slot: u64,
        signature: String,
    ) -> Result<IndexedCheckpointV2, IndexerError> {
        let pool = self.pool_pubkey()?;
        let master = self.master_pubkey()?;
        let domain = self.domain_bytes()?;
        let (ckpt, indexed) = decode_authenticated_checkpoint_v2(
            pubkey, owner, raw, &pool, &master, &domain, slot, signature,
        )?;
        self.verify_checkpoint_against_history(&ckpt)?;
        if let Some(existing) = self.checkpoints.get(&ckpt.sequence) {
            if existing.global_root_hex != indexed.global_root_hex
                || existing.lane_sequences != indexed.lane_sequences
            {
                return Err(IndexerError::CheckpointSequenceConflict {
                    sequence: ckpt.sequence,
                });
            }
            return Ok(existing.clone());
        }
        self.checkpoints.insert(ckpt.sequence, indexed.clone());
        Ok(indexed)
    }

    /// Verify a checkpoint's `global_root` against historical indexed lane roots.
    pub fn verify_checkpoint_against_history(
        &self,
        ckpt: &PairForestCheckpoint24,
    ) -> Result<(), IndexerError> {
        let mut lane_roots: [Digest24; LANE_COUNT_24] = [[aspis_core::field::M31::ZERO; 10]; 8];
        for (lane, &seq) in ckpt.lane_sequences.iter().enumerate() {
            let idx = seq as usize;
            let root_hex = self.lane_root_history_hex[lane].get(idx).ok_or(
                IndexerError::CheckpointLaneRegression {
                    sequence: ckpt.sequence,
                    lane,
                },
            )?;
            let root_bytes = hex_decode_fixed::<POSEIDON24_DIGEST_BYTES>(root_hex)?;
            lane_roots[lane] = decode_digest24_canonical(&root_bytes)
                .map_err(|_| IndexerError::NonCanonicalDigest)?;
        }
        let expected_global = pair_forest_global_root_24(&lane_roots);
        if expected_global != ckpt.global_root {
            return Err(IndexerError::CheckpointRootMismatch {
                sequence: ckpt.sequence,
            });
        }
        Ok(())
    }

    /// Reconcile indexed state against a finalised snapshot of Pool accounts
    /// (`ASPF24L1` v3 lanes, `ASPF24C3` checkpoints, `ASP2` root pages, and
    /// `ASNF24V1` deterministic B1 nullifier markers).
    pub fn reconcile_snapshot(
        &mut self,
        snapshot_rows: &[Value],
        commitment: RpcCommitmentV2,
        slot: u64,
    ) -> Result<(), IndexerError> {
        commitment.require_finalized()?;
        let pool = self.pool_pubkey()?;
        let master = self.master_pubkey()?;
        let domain = self.domain_bytes()?;

        let mut seen_lanes: BTreeMap<usize, PairForestLaneState24> = BTreeMap::new();
        let mut new_checkpoints: Vec<IndexedCheckpointV2> = Vec::new();
        let mut new_markers: BTreeMap<String, IndexedNullifierMarkerV2> = BTreeMap::new();
        let mut new_pages: BTreeMap<String, IndexedRootPageV2> = BTreeMap::new();

        for row in snapshot_rows {
            let pk_s = row["pubkey"]
                .as_str()
                .ok_or_else(|| IndexerError::InvalidAccount("missing pubkey".into()))?;
            let owner_s = row["account"]["owner"]
                .as_str()
                .ok_or_else(|| IndexerError::InvalidAccount("missing owner".into()))?;
            let data_b64 = row["account"]["data"][0]
                .as_str()
                .ok_or_else(|| IndexerError::InvalidAccount("missing base64 data".into()))?;
            let pk = Pubkey::from_str(pk_s)
                .map_err(|e| IndexerError::InvalidAccount(e.to_string()))?;
            let owner = Pubkey::from_str(owner_s)
                .map_err(|e| IndexerError::InvalidAccount(e.to_string()))?;
            let raw = decode_base64_exact(data_b64)?;

            if raw.len() == LANE_ACCOUNT_24_BYTES {
                match decode_authenticated_lane_v2(&pk, &owner, &raw, &pool, &master) {
                    Ok(lane) => {
                        seen_lanes.insert(usize::from(lane.lane_id), lane);
                    }
                    Err(IndexerError::MasterMismatch) => continue,
                    Err(e) => return Err(e),
                }
            } else if raw.len() == CHECKPOINT_ACCOUNT_24_BYTES {
                match decode_authenticated_checkpoint_v2(
                    &pk,
                    &owner,
                    &raw,
                    &pool,
                    &master,
                    &domain,
                    slot,
                    "snapshot".into(),
                ) {
                    Ok((ckpt, indexed)) => {
                        self.verify_checkpoint_against_history(&ckpt)?;
                        new_checkpoints.push(indexed);
                    }
                    Err(IndexerError::MasterMismatch) => continue,
                    Err(e) => return Err(e),
                }
            } else if raw.len() == NULLIFIER_MARKER_24_BYTES {
                // Deterministic B1 marker: only accept markers derived from THIS pool's master.
                match decode_authenticated_marker_v2(&pk, &owner, &raw, &pool, &master, slot) {
                    Ok((nf_bytes, marker)) => {
                        new_markers.insert(hex_encode(&nf_bytes), marker);
                    }
                    Err(IndexerError::MarkerAddressMismatch) => continue,
                    Err(e) => return Err(e),
                }
            } else if raw.len() == ROOT_PAGE_24_ACCOUNT_BYTES {
                match decode_authenticated_root_page_v2(&pk, &owner, &raw, &pool, &master) {
                    Ok(page) => {
                        let key = format!("{}:{}", page.lane_id, page.page_number);
                        new_pages.insert(key, page);
                    }
                    Err(IndexerError::MasterMismatch) => continue,
                    Err(e) => return Err(e),
                }
            }
        }

        if seen_lanes.len() != LANE_COUNT_24 {
            return Err(IndexerError::ReconciliationMismatch(format!(
                "expected {LANE_COUNT_24} lanes, got {}",
                seen_lanes.len()
            )));
        }
        for lane_id in 0..LANE_COUNT_24 {
            let on_chain = &seen_lanes[&lane_id];
            let on_chain_root_hex = hex_encode(&encode_digest24_canonical(&on_chain.tree.root));
            if on_chain.tree.next_leaf_index != self.lane_counts[lane_id]
                || on_chain_root_hex != self.lane_roots_hex[lane_id]
            {
                return Err(IndexerError::ReconciliationMismatch(format!(
                    "lane {lane_id} mismatch: indexed count={} root={}, on-chain count={} root={}",
                    self.lane_counts[lane_id],
                    self.lane_roots_hex[lane_id],
                    on_chain.tree.next_leaf_index,
                    on_chain_root_hex
                )));
            }
        }

        // Verify every spend's nullifier has an authenticated marker and vice versa.
        for s in &self.spends {
            if !new_markers.contains_key(&s.nullifier_hex) {
                return Err(IndexerError::ReconciliationMismatch(format!(
                    "spend nullifier {} missing on-chain marker",
                    s.nullifier_hex
                )));
            }
        }
        if new_markers.len() != self.spends.len() {
            return Err(IndexerError::ReconciliationMismatch(format!(
                "marker count mismatch: indexed spends={}, on-chain markers={}",
                self.spends.len(),
                new_markers.len()
            )));
        }
        for ckpt in new_checkpoints {
            if let Some(existing) = self.checkpoints.get(&ckpt.sequence) {
                if existing.global_root_hex != ckpt.global_root_hex
                    || existing.lane_sequences != ckpt.lane_sequences
                {
                    return Err(IndexerError::CheckpointSequenceConflict {
                        sequence: ckpt.sequence,
                    });
                }
            } else {
                self.checkpoints.insert(ckpt.sequence, ckpt);
            }
        }
        // Verify every root recorded in every per-lane ASP2 root page matches the
        // reconstructed lane root history (slot j stores root after leaf index j).
        for page in new_pages.values() {
            let lane = usize::from(page.lane_id);
            for (offset, root_hex) in page.roots_hex.iter().enumerate() {
                let seq = page.first_sequence + offset as u64;
                let expected = self.lane_root_history_hex[lane].get(seq as usize).ok_or_else(
                    || {
                        IndexerError::ReconciliationMismatch(format!(
                            "ASP2 page {}:{} seq {seq} exceeds indexed lane history {}",
                            page.lane_id,
                            page.page_number,
                            self.lane_root_history_hex[lane].len()
                        ))
                    },
                )?;
                if expected != root_hex {
                    return Err(IndexerError::ReconciliationMismatch(format!(
                        "ASP2 page {}:{} seq {seq} root mismatch",
                        page.lane_id, page.page_number
                    )));
                }
            }
        }
        self.markers = new_markers;
        self.root_pages = new_pages;
        Ok(())
    }

    /// Authenticate and decode one `ASNF24V1` marker (used by reconciliation tests).
    #[allow(dead_code)]
    pub fn record_marker_account(
        &mut self,
        pubkey: &Pubkey,
        owner: &Pubkey,
        raw: &[u8],
        slot: u64,
    ) -> Result<IndexedNullifierMarkerV2, IndexerError> {
        let pool = self.pool_pubkey()?;
        let master = self.master_pubkey()?;
        let (nf_bytes, rec) =
            decode_authenticated_marker_v2(pubkey, owner, raw, &pool, &master, slot)?;
        let key = hex_encode(&nf_bytes);
        if self.markers.contains_key(&key) {
            return Err(IndexerError::DuplicateMarker);
        }
        self.markers.insert(key, rec.clone());
        Ok(rec)
    }

    pub fn wallet_rescan_bundle(&self, accounts_snapshot: Vec<Value>) -> WalletRescanBundleV2 {
        WalletRescanBundleV2 {
            magic: INDEXER_STATE_MAGIC.to_owned(),
            version: INDEXER_STATE_VERSION,
            commitment: "finalized".to_owned(),
            pool: self.config.pool.clone(),
            master: self.config.master.clone(),
            asset_id: self.config.asset_id,
            last_finalized_slot: self.last_finalized_slot,
            lane_counts: self.lane_counts,
            lane_roots_hex: self.lane_roots_hex.clone(),
            checkpoints: self.checkpoints.values().cloned().collect(),
            marker_count: self.markers.len(),
            transactions: self.raw_transactions.clone(),
            accounts_snapshot,
        }
    }

    fn compute_checksum(state: &IndexerStateV2) -> Result<[u8; 32], IndexerError> {
        let payload =
            serde_json::to_vec(state).map_err(|e| IndexerError::Json(e.to_string()))?;
        let mut h = Sha256::new();
        h.update(INDEXER_CHECKSUM_DOMAIN);
        h.update((payload.len() as u64).to_le_bytes());
        h.update(&payload);
        Ok(h.finalize().into())
    }

    pub fn persist_atomic(&self, path: &Path) -> Result<(), IndexerError> {
        let parent = path.parent().unwrap_or_else(|| Path::new("."));
        if !parent.exists() {
            let mut db = fs::DirBuilder::new();
            db.recursive(true).mode(0o700);
            db.create(parent)
                .map_err(|e| IndexerError::Io(format!("mkdir: {e}")))?;
            fs::set_permissions(parent, fs::Permissions::from_mode(0o700))
                .map_err(|e| IndexerError::Io(format!("chmod dir: {e}")))?;
        }
        let checksum = Self::compute_checksum(self)?;
        let env = PersistedEnvelopeV2 {
            state: self.clone(),
            checksum_sha256_hex: hex_encode(&checksum),
        };
        let bytes = serde_json::to_vec(&env).map_err(|e| IndexerError::Json(e.to_string()))?;
        let tmp = parent.join(format!(
            ".{}.tmp.{}",
            path.file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("indexer-state"),
            std::process::id()
        ));
        let mut f = OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .mode(0o600)
            .open(&tmp)
            .map_err(|e| IndexerError::Io(format!("open tmp: {e}")))?;
        f.write_all(&bytes)
            .map_err(|e| IndexerError::Io(format!("write tmp: {e}")))?;
        f.sync_all()
            .map_err(|e| IndexerError::Io(format!("sync tmp: {e}")))?;
        drop(f);
        fs::rename(&tmp, path).map_err(|e| IndexerError::Io(format!("rename: {e}")))?;
        if let Ok(d) = fs::File::open(parent) {
            let _ = d.sync_all();
        }
        Ok(())
    }

    pub fn load_verified(path: &Path) -> Result<Self, IndexerError> {
        let bytes = fs::read(path).map_err(|e| IndexerError::Io(format!("read: {e}")))?;
        let env: PersistedEnvelopeV2 =
            serde_json::from_slice(&bytes).map_err(|e| IndexerError::Json(e.to_string()))?;
        if env.state.magic != INDEXER_STATE_MAGIC || env.state.version != INDEXER_STATE_VERSION {
            return Err(IndexerError::ChecksumMismatch);
        }
        let expected = hex_encode(&Self::compute_checksum(&env.state)?);
        if expected != env.checksum_sha256_hex {
            return Err(IndexerError::ChecksumMismatch);
        }
        Ok(env.state)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_pool::pair_forest_w24::{
        encode_pair_forest_deposit_w24_instruction, pool_v1_pair_forest_nullifier_marker_24_address,
        NULLIFIER_MARKER_24_MAGIC,
    };
    use aspis_pool::{
        pool_v1_pair_forest_checkpoint_address, pool_v1_pair_forest_lane_address,
        pool_v1_pair_forest_master_address, pool_v1_root_page_address,
    };
    use aspis_statement::pool_v1::f5w24_types::{
        pair_forest_output_lane_24, PairForestTerminalRequest24, PrivateTransferPublic24,
        WithdrawalPublic24, ROOT_PAGE_24_CAPACITY, ROOT_PAGE_24_CAPACITY_LOG2,
        ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES, ROOT_PAGE_24_MAGIC,
        ROOT_PAGE_24_VERSION,
    };
    use aspis_statement::poseidon24::pair_leaf_compress_24;
    use base64::{engine::general_purpose::STANDARD, Engine};
    use serde_json::json;

    fn b58(input: &[u8]) -> String {
        const A: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
        let zeros = input.iter().take_while(|&&b| b == 0).count();
        let mut digits = Vec::<u8>::new();
        for &byte in input {
            let mut carry = u32::from(byte);
            for d in &mut digits {
                carry += u32::from(*d) << 8;
                *d = (carry % 58) as u8;
                carry /= 58;
            }
            while carry > 0 {
                digits.push((carry % 58) as u8);
                carry /= 58;
            }
        }
        let mut out = String::new();
        for _ in 0..zeros {
            out.push('1');
        }
        for &d in digits.iter().rev() {
            out.push(A[d as usize] as char);
        }
        out
    }

    fn digest_from_u32(v: u32) -> Digest24 {
        let mut d = [aspis_core::field::M31::ZERO; 10];
        d[0] = aspis_core::field::M31(v);
        d
    }

    fn fixture_config() -> (Pubkey, Pubkey, Pubkey, [u8; 32], IndexerConfigV2) {
        let pool = Pubkey::new_from_array([0x11; 32]);
        let mint = aspis_pool::NATIVE_SOL_ASSET_MINT;
        let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
        let domain = [0x55; 32];
        let cfg = IndexerConfigV2 {
            pool: pool.to_string(),
            master: master.to_string(),
            mint: mint.to_string(),
            domain_hex: hex_encode(&domain),
            asset_id: 0,
            creation_signature: None,
        };
        (pool, master, mint, domain, cfg)
    }

    #[test]
    fn rejects_non_finalized_commitment() {
        let (_, _, _, _, cfg) = fixture_config();
        let mut st = IndexerStateV2::new(cfg).unwrap();
        let tx = json!({});
        assert!(matches!(
            st.apply_finalized_tx(&tx, RpcCommitmentV2::Processed),
            Err(IndexerError::NonFinalizedCommitment(RpcCommitmentV2::Processed))
        ));
        assert!(matches!(
            st.apply_finalized_tx(&tx, RpcCommitmentV2::Confirmed),
            Err(IndexerError::NonFinalizedCommitment(RpcCommitmentV2::Confirmed))
        ));
        assert!(matches!(
            st.reconcile_snapshot(&[], RpcCommitmentV2::Confirmed, 1),
            Err(IndexerError::NonFinalizedCommitment(RpcCommitmentV2::Confirmed))
        ));
    }

    #[test]
    fn option_b3_pair_leaf_distinguishes_occupancy_and_allows_zero() {
        let zero = [aspis_core::field::M31::ZERO; 10];
        let a = digest_from_u32(42);
        let single = IndexedPairLeafV2::from_single(0, 0, a, 10, true, false);
        let pair_zero = IndexedPairLeafV2::from_pair(0, 0, a, zero, 10);
        assert!(!single.second_occupied);
        assert!(pair_zero.second_occupied);
        assert_ne!(single.leaf_digest, pair_zero.leaf_digest);
        assert_eq!(
            single.leaf_digest,
            encode_digest24_canonical(&pair_leaf_compress_24(&a, &zero, false))
        );
        assert_eq!(
            pair_zero.leaf_digest,
            encode_digest24_canonical(&pair_leaf_compress_24(&a, &zero, true))
        );
        // Zero first commitment is also accepted (delta = 0 under Option B3).
        let zero_single = IndexedPairLeafV2::from_single(0, 1, zero, 11, false, true);
        assert_eq!(
            zero_single.leaf_digest,
            encode_digest24_canonical(&pair_leaf_compress_24(&zero, &zero, false))
        );
    }

    #[test]
    fn deposit_transfer_withdrawal_checkpoint_and_reconciliation() {
        let (pool, master, _mint, domain, cfg) = fixture_config();
        let mut st = IndexerStateV2::new(cfg).unwrap();

        // 1. AS2D v2 deposit on lane 3, leaf index 0.
        let owner = digest_from_u32(7);
        let lane3 = pool_v1_pair_forest_lane_address(&pool, &master, 3).unwrap().0;
        let dep_bytes =
            encode_pair_forest_deposit_w24_instruction(&owner, 1000, 3, 0).unwrap();
        let tx_dep = json!({
            "version": 1,
            "slot": 100,
            "meta": { "err": null },
            "transaction": {
                "signatures": ["sig_dep_1"],
                "message": {
                    "accountKeys": [master.to_string(), lane3.to_string(), pool.to_string()],
                    "instructions": [{
                        "programIdIndex": 2,
                        "accounts": [0, 1],
                        "data": b58(&dep_bytes)
                    }]
                }
            }
        });
        assert!(st.apply_finalized_tx(&tx_dep, RpcCommitmentV2::Finalized).unwrap());
        assert_eq!(st.lane_counts[3], 1);
        assert_eq!(st.deposits.len(), 1);
        assert!(!st.leaves[3][0].second_occupied);

        // Stale leaf index must be rejected without mutating state.
        let stale_bytes =
            encode_pair_forest_deposit_w24_instruction(&owner, 500, 3, 0).unwrap();
        let tx_stale = json!({
            "version": 1,
            "slot": 101,
            "meta": { "err": null },
            "transaction": {
                "signatures": ["sig_stale"],
                "message": {
                    "accountKeys": [master.to_string(), lane3.to_string(), pool.to_string()],
                    "instructions": [{
                        "programIdIndex": 2,
                        "accounts": [0, 1],
                        "data": b58(&stale_bytes)
                    }]
                }
            }
        });
        let pre = st.clone();
        assert!(matches!(
            st.apply_finalized_tx(&tx_stale, RpcCommitmentV2::Finalized),
            Err(IndexerError::StaleLeafIndex { lane: 3, expected: 1, got: 0 })
        ));
        assert_eq!(st.seen_signatures, pre.seen_signatures);
        assert_eq!(st.last_finalized_slot, pre.last_finalized_slot);

        // 2. Duplicate signature and slot regression rejected.
        assert!(matches!(
            st.apply_finalized_tx(&tx_dep, RpcCommitmentV2::Finalized),
            Err(IndexerError::DuplicateSignature(_))
        ));
        let mut tx_old_slot = tx_dep.clone();
        tx_old_slot["transaction"]["signatures"][0] = json!("sig_old");
        tx_old_slot["slot"] = json!(99);
        assert!(matches!(
            st.apply_finalized_tx(&tx_old_slot, RpcCommitmentV2::Finalized),
            Err(IndexerError::SlotRegression { prev: 100, got: 99 })
        ));

        // 3. ASQ2 private transfer (second_occupied = true).
        let nf1 = digest_from_u32(101);
        let out_lane_1 = pair_forest_output_lane_24(&nf1).unwrap();
        let rec_cm = digest_from_u32(202);
        let chg_cm = [aspis_core::field::M31::ZERO; 10]; // zero change allowed in B3!
        let req1 = PairForestTerminalRequest24 {
            verifier_profile: [0xaa; 32],
            verifier_release: [0xbb; 32],
            pool: pool.to_bytes(),
            output_lane: out_lane_1,
            checkpoint_sequence: 0,
            payment: PaymentPublic24::PrivateTransfer(PrivateTransferPublic24 {
                pool: master.to_bytes(),
                deployment_domain: domain,
                anchor_sequence: 0,
                anchor_root: digest_from_u32(0),
                nullifier: nf1,
                asset_id: aspis_core::field::M31::ZERO,
                recipient_commitment: rec_cm,
                change_commitment: chg_cm,
                fee_amount: 0,
                fee_payout_token_account: [0u8; 32],
                delivery_digest: [0x33; 32],
            }),
        };
        let mut req1_bytes = req1.encode().unwrap().to_vec();
        req1_bytes.extend_from_slice(&[0u8; 4]);
        let tx_tr = json!({
            "version": 1,
            "slot": 102,
            "meta": { "err": null },
            "transaction": {
                "signatures": ["sig_tr_1"],
                "message": {
                    "accountKeys": [master.to_string(), pool.to_string()],
                    "instructions": [{
                        "programIdIndex": 1,
                        "accounts": [0],
                        "data": b58(&req1_bytes)
                    }]
                }
            }
        });
        assert!(st.apply_finalized_tx(&tx_tr, RpcCommitmentV2::Finalized).unwrap());
        assert!(st.spends[0].second_occupied);

        // 4. ASQ2 withdrawal (second_occupied = false).
        let nf2 = digest_from_u32(303);
        let out_lane_2 = pair_forest_output_lane_24(&nf2).unwrap();
        let req2 = PairForestTerminalRequest24 {
            verifier_profile: [0xaa; 32],
            verifier_release: [0xbb; 32],
            pool: pool.to_bytes(),
            output_lane: out_lane_2,
            checkpoint_sequence: 0,
            payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
                pool: master.to_bytes(),
                deployment_domain: domain,
                anchor_sequence: 0,
                anchor_root: digest_from_u32(0),
                nullifier: nf2,
                asset_id: aspis_core::field::M31::ZERO,
                amount: 250,
                destination_token_account: [0x44; 32],
                change_commitment: digest_from_u32(404),
                fee_amount: 37,
                fee_payout_token_account: [0x55; 32],
                delivery_digest: [0x66; 32],
            }),
        };
        let mut req2_bytes = req2.encode().unwrap().to_vec();
        req2_bytes.extend_from_slice(&[0u8; 4]);
        let tx_wd = json!({
            "version": 1,
            "slot": 103,
            "meta": { "err": null },
            "transaction": {
                "signatures": ["sig_wd_1"],
                "message": {
                    "accountKeys": [master.to_string(), pool.to_string()],
                    "instructions": [{
                        "programIdIndex": 1,
                        "accounts": [0],
                        "data": b58(&req2_bytes)
                    }]
                }
            }
        });
        assert!(st.apply_finalized_tx(&tx_wd, RpcCommitmentV2::Finalized).unwrap());
        assert!(!st.spends[1].second_occupied);

        // 5. Build authenticated on-chain snapshot (8 lanes + checkpoint 0 + root page 0 + 2 markers).
        let mut lane_roots = [digest_from_u32(0); 8];
        let mut snapshot = Vec::new();
        for l in 0..8usize {
            let tree = st.rebuild_lane_tree(l).unwrap();
            lane_roots[l] = tree.root;
            let (lane_pk, lane_bump) =
                pool_v1_pair_forest_lane_address(&pool, &master, l as u8).unwrap();
            let lane_state = PairForestLaneState24 {
                master: master.to_bytes(),
                lane_id: l as u8,
                bump: lane_bump,
                tree,
            };
            snapshot.push(json!({
                "pubkey": lane_pk.to_string(),
                "account": {
                    "owner": pool.to_string(),
                    "data": [STANDARD.encode(lane_state.encode()), "base64"]
                }
            }));
        }
        let global_root = pair_forest_global_root_24(&lane_roots);
        let (ckpt_pk, ckpt_bump) =
            pool_v1_pair_forest_checkpoint_address(&pool, &master, 0);
        let ckpt = PairForestCheckpoint24 {
            master: master.to_bytes(),
            deployment_domain: domain,
            sequence: 0,
            global_root,
            lane_sequences: st.lane_counts,
            bump: ckpt_bump,
        };
        snapshot.push(json!({
            "pubkey": ckpt_pk.to_string(),
            "account": {
                "owner": pool.to_string(),
                "data": [STANDARD.encode(ckpt.encode()), "base64"]
            }
        }));

        // Per-lane ASP2 page 0 for lane 3 stores lane 3's roots (genesis empty root at seq 0,
        // post-deposit root at seq 1).
        let (lane3_pk, _) = pool_v1_pair_forest_lane_address(&pool, &master, 3).unwrap();
        let (page_pk, _) = pool_v1_root_page_address(&pool, &lane3_pk, 0);
        let empty_root = IncrementalMerkleTree24::empty().root;
        let lane3_after_dep = lane_roots[3];
        let mut page_bytes = vec![0u8; ROOT_PAGE_24_HEADER_BYTES + ROOT_PAGE_24_CAPACITY * 40];
        page_bytes[0..4].copy_from_slice(&ROOT_PAGE_24_MAGIC);
        page_bytes[4] = ROOT_PAGE_24_VERSION;
        page_bytes[5] = ROOT_PAGE_24_CAPACITY_LOG2;
        page_bytes[6] = ROOT_PAGE_24_DIGEST_VER;
        page_bytes[8..40].copy_from_slice(&lane3_pk.to_bytes());
        page_bytes[40..48].copy_from_slice(&0u64.to_le_bytes());
        page_bytes[48..56].copy_from_slice(&0u64.to_le_bytes());
        page_bytes[56..64].copy_from_slice(&2u64.to_le_bytes());
        page_bytes[64..104].copy_from_slice(&encode_digest24_canonical(&empty_root));
        page_bytes[104..144].copy_from_slice(&encode_digest24_canonical(&lane3_after_dep));
        snapshot.push(json!({
            "pubkey": page_pk.to_string(),
            "account": {
                "owner": pool.to_string(),
                "data": [STANDARD.encode(&page_bytes), "base64"]
            }
        }));

        for nf in [nf1, nf2] {
            let nf_b = encode_digest24_canonical(&nf);
            let (mk_pk, _) =
                pool_v1_pair_forest_nullifier_marker_24_address(&pool, &master, &nf_b).unwrap();
            let mut mk_raw = Vec::with_capacity(48);
            mk_raw.extend_from_slice(NULLIFIER_MARKER_24_MAGIC);
            mk_raw.extend_from_slice(&nf_b);
            snapshot.push(json!({
                "pubkey": mk_pk.to_string(),
                "account": {
                    "owner": pool.to_string(),
                    "data": [STANDARD.encode(&mk_raw), "base64"]
                }
            }));
        }

        // Positive reconciliation passes.
        st.reconcile_snapshot(&snapshot, RpcCommitmentV2::Finalized, 104)
            .unwrap();
        assert_eq!(st.checkpoints.len(), 1);
        assert_eq!(st.markers.len(), 2);
        assert_eq!(st.root_pages.len(), 1);

        // Negative: tampered checkpoint global root rejected.
        let mut bad_ckpt = ckpt;
        bad_ckpt.global_root = digest_from_u32(999);
        assert!(matches!(
            st.record_checkpoint_account(&ckpt_pk, &pool, &bad_ckpt.encode(), 105, "bad".into()),
            Err(IndexerError::CheckpointRootMismatch { sequence: 0 })
        ));

        // Negative: wrong marker PDA rejected.
        let nf_b = encode_digest24_canonical(&nf1);
        let mut mk_raw = Vec::with_capacity(48);
        mk_raw.extend_from_slice(NULLIFIER_MARKER_24_MAGIC);
        mk_raw.extend_from_slice(&nf_b);
        let fake_pk = Pubkey::new_from_array([0x99; 32]);
        assert!(matches!(
            crate::decoder::decode_authenticated_marker_v2(&fake_pk, &pool, &mk_raw, &pool, &master, 105),
            Err(IndexerError::MarkerAddressMismatch)
        ));

        // Negative: extra unindexed on-chain marker rejected by reconciliation.
        let mut extra_snap = snapshot.clone();
        let nf3 = encode_digest24_canonical(&digest_from_u32(777));
        let (mk3_pk, _) =
            pool_v1_pair_forest_nullifier_marker_24_address(&pool, &master, &nf3).unwrap();
        let mut mk3_raw = Vec::with_capacity(48);
        mk3_raw.extend_from_slice(NULLIFIER_MARKER_24_MAGIC);
        mk3_raw.extend_from_slice(&nf3);
        extra_snap.push(json!({
            "pubkey": mk3_pk.to_string(),
            "account": {
                "owner": pool.to_string(),
                "data": [STANDARD.encode(&mk3_raw), "base64"]
            }
        }));
        assert!(matches!(
            st.reconcile_snapshot(&extra_snap, RpcCommitmentV2::Finalized, 105),
            Err(IndexerError::ReconciliationMismatch(_))
        ));

        // Negative: persist, reload, and detect 1-byte tamper.
        let tmp_path = std::env::temp_dir().join(format!(
            "aspis-v2-indexer-test-{}.json",
            std::process::id()
        ));
        st.persist_atomic(&tmp_path).unwrap();
        let reloaded = IndexerStateV2::load_verified(&tmp_path).unwrap();
        assert_eq!(reloaded.lane_counts, st.lane_counts);
        assert_eq!(reloaded.checkpoints.len(), 1);
        let mut tampered = fs::read(&tmp_path).unwrap();
        tampered[20] ^= 0x01;
        fs::write(&tmp_path, tampered).unwrap();
        assert!(matches!(
            IndexerStateV2::load_verified(&tmp_path),
            Err(IndexerError::ChecksumMismatch | IndexerError::Json(_))
        ));
        let _ = fs::remove_file(&tmp_path);
    }
}
