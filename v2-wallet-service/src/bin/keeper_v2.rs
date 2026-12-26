//! Periodic width-24 `AS2C` checkpoint keeper for Aspis V2 (`V2-PIN-5`).
//!
//! Models every safety check of the V1 checkpoint operator
//! (`crates/aspis-pool-wallet-v1/src/lane_forest_checkpoint_operator_v2.rs`), adapted to the
//! candidate width-24 Pool (`ASM8` v5 master, `ASPF24L1` v3 lanes, `ASPF24C3`
//! checkpoints, `AS2C` instruction) and local/JSON-RPC service helpers in `v2-wallet-service`.
//!
//! Modes:
//! - `keeper_v2 once <config.json>` -> run one reconciliation/checkpoint tick and print JSON.
//! - `keeper_v2 run <config.json>`  -> poll every `interval_ms` (optional `health_listen`
//!   serves loopback `GET /health`, optional `max_ticks` stops after N ticks).
//!
//! Safety invariants:
//! - Never prints key material or `rpc_url`.
//! - Enforces `0o700` journal directory, `0o600` journal file, exclusive POSIX `flock`, and
//!   domain-separated SHA-256 checksum over the entire `ASJ24V1` journal image.
//! - Persists every signed transaction byte-for-byte BEFORE calling `sendTransaction` and never
//!   re-signs or rebuilds a `Signed` record for the same checkpoint sequence unless the on-chain
//!   sequence has advanced (`Superseded`) or the blockhash has expired (`Expired`).
//! - Verifies finalized post-state (`master` static binding, `has_checkpoint`, sequence advance,
//!   checkpoint PDA, bump byte at offset 184, `lane_sequences`, and recomputed `global_root`)
//!   before recording `Finalized`.

use aspis_pool::pair_forest_w24::encode_pair_forest_checkpoint_w24_instruction;
use aspis_pool::{
    pool_v1_pair_forest_checkpoint_address, pool_v1_pair_forest_lane_address,
    pool_v1_pair_forest_master_address, NATIVE_SOL_ASSET_MINT,
};
use aspis_statement::pool_v1::f5w24_types::{
    PairForestCheckpoint24, PairForestLaneState24, CHECKPOINT_ACCOUNT_24_BYTES,
};
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_master_v1, PoolV1PairForestMasterV1,
    POOL_V1_PAIR_FOREST_ALL_LANES_MASK, POOL_V1_PAIR_FOREST_LANE_COUNT,
};
use aspis_statement::poseidon24::{pair_forest_global_root_24, Digest24};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signature as Ed25519Signature, Signer, SigningKey, Verifier};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_program::{
    hash::Hash,
    instruction::{AccountMeta, Instruction},
    message::{v0, VersionedMessage},
    pubkey::Pubkey,
};
use std::{
    fs,
    net::TcpListener,
    path::{Path, PathBuf},
    str::FromStr,
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex,
    },
    thread,
    time::Duration,
};
use v2_wallet_service::{
    durable_write, encode_base58, ensure_private_dir, hex_decode_fixed, hex_encode, load_key, p,
    pk_of, read_http_request, respond, rpc_call, unix_time_ms, COMPUTE_BUDGET, STRICT_CU_LIMIT,
};

const JOURNAL_MAGIC: [u8; 4] = *b"ASJ2";
const JOURNAL_VERSION: u64 = 1;
const JOURNAL_CHECKSUM_DOMAIN: &[u8] = b"aspis:pool-v2:w24-checkpoint-journal:sha256:v1";
const MASTER_STATIC_DOMAIN: &[u8] = b"aspis:pool-v2:w24-master-static:sha256:v2";
const MAX_JOURNAL_RECORDS: usize = 100_000;
const MAX_TX_WIRE_BYTES: usize = 4_096;
const MAX_PRIORITY_LAMPORTS: u64 = 100_000;
const DEFAULT_INTERVAL_MS: u64 = 5_000;
const DEFAULT_MIN_CU_LIMIT: u32 = STRICT_CU_LIMIT;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeeperError {
    WrongPayer,
    GenesisMismatch,
    InvalidSnapshot(String),
    LaneRegression,
    BlockhashExpired,
    SimulationFailed(String),
    InvalidSignature,
    RpcFailed(String),
    SubmissionMismatch,
    FinalizedExecutionFailed(String),
    FinalizedStateMismatch(String),
    InvalidJournal(String),
    JournalConflict(String),
    ImageTooLarge,
    SerializationFailed(String),
}

impl std::fmt::Display for KeeperError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccountSnapshot {
    pub address: Pubkey,
    pub owner: Pubkey,
    pub executable: bool,
    pub data: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointSnapshot {
    pub context_slot: u64,
    pub master: AccountSnapshot,
    pub lanes: [AccountSnapshot; POOL_V1_PAIR_FOREST_LANE_COUNT],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockhashSnapshot {
    pub context_slot: u64,
    pub block_height: u64,
    pub last_valid_block_height: u64,
    pub blockhash: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConfirmationState {
    Pending,
    Failed(String),
    Finalized {
        cu: Option<u64>,
        master: AccountSnapshot,
        checkpoint: AccountSnapshot,
    },
}

pub trait KeeperRpc {
    fn verify_genesis(&self, expected: &str) -> Result<(), KeeperError>;
    fn fetch_snapshot(
        &self,
        pool: Pubkey,
        master: Pubkey,
        lanes: &[Pubkey; POOL_V1_PAIR_FOREST_LANE_COUNT],
    ) -> Result<CheckpointSnapshot, KeeperError>;
    fn fetch_blockhash(&self) -> Result<BlockhashSnapshot, KeeperError>;
    fn fetch_block_height(&self) -> Result<u64, KeeperError>;
    fn is_blockhash_valid(&self, blockhash: [u8; 32]) -> Result<bool, KeeperError>;
    fn simulate_tx(&self, wire: &[u8]) -> Result<Option<u64>, KeeperError>;
    fn submit_tx(&self, wire: &[u8]) -> Result<[u8; 64], KeeperError>;
    fn confirm_finalized(
        &self,
        sig: [u8; 64],
        pool: Pubkey,
        master: Pubkey,
        checkpoint: Pubkey,
    ) -> Result<ConfirmationState, KeeperError>;
}

pub trait KeeperSigner {
    fn fee_payer(&self) -> Pubkey;
    fn sign_message(&self, serialized_message: &[u8]) -> Result<[u8; 64], KeeperError>;
}

struct Ed25519KeeperSigner(SigningKey);

impl KeeperSigner for Ed25519KeeperSigner {
    fn fee_payer(&self) -> Pubkey {
        pk_of(&self.0)
    }

    fn sign_message(&self, serialized_message: &[u8]) -> Result<[u8; 64], KeeperError> {
        Ok(self.0.sign(serialized_message).to_bytes())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JournalStage {
    Signed,
    Submitted,
    Finalized,
    Superseded,
    Expired,
}

impl JournalStage {
    fn as_str(self) -> &'static str {
        match self {
            Self::Signed => "signed",
            Self::Submitted => "submitted",
            Self::Finalized => "finalized",
            Self::Superseded => "superseded",
            Self::Expired => "expired",
        }
    }

    fn from_str(s: &str) -> Result<Self, KeeperError> {
        match s {
            "signed" => Ok(Self::Signed),
            "submitted" => Ok(Self::Submitted),
            "finalized" => Ok(Self::Finalized),
            "superseded" => Ok(Self::Superseded),
            "expired" => Ok(Self::Expired),
            other => Err(KeeperError::InvalidJournal(format!(
                "unknown stage {other}"
            ))),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JournalRecord {
    pub sequence: u64,
    pub snapshot_slot: u64,
    pub lane_sequences: [u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
    pub master_static_binding: [u8; 32],
    pub expected_global_root: [u8; 40],
    pub instruction_sha256: [u8; 32],
    pub message_sha256: [u8; 32],
    pub recent_blockhash: [u8; 32],
    pub last_valid_block_height: u64,
    pub transaction_signature: [u8; 64],
    pub signed_wire: Vec<u8>,
    pub stage: JournalStage,
    pub created_at_ms: u64,
    pub finalized_cu: Option<u64>,
    pub finalized_poststate_sha256: Option<[u8; 32]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JournalState {
    pub pool: Pubkey,
    pub master: Pubkey,
    pub mint: Pubkey,
    pub records: Vec<JournalRecord>,
}

fn sha256_bytes(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

fn encode_digest24_raw(d: &Digest24) -> [u8; 40] {
    aspis_statement::poseidon24::encode_digest24_canonical(d)
}

fn journal_checksum(payload_json: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(JOURNAL_CHECKSUM_DOMAIN);
    h.update(JOURNAL_MAGIC);
    h.update(JOURNAL_VERSION.to_le_bytes());
    h.update((payload_json.len() as u64).to_le_bytes());
    h.update(payload_json);
    h.finalize().into()
}

fn master_static_binding(master: &PoolV1PairForestMasterV1) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(MASTER_STATIC_DOMAIN);
    h.update(master.identity.pool);
    h.update(master.identity.asset_mint);
    h.update(master.identity.token_program);
    h.update(master.identity.asset_id.to_le_bytes());
    h.update(master.identity.deployment_domain);
    h.update([master.verifier_policy.flags]);
    h.update(master.verifier_policy.registry_program);
    h.update(master.verifier_policy.registry_authority);
    h.update(master.verifier_policy.policy_binding);
    h.update([master.initialized_lane_mask, master.vault_authority_bump]);
    h.finalize().into()
}

fn validate_journal_state(state: &JournalState) -> Result<(), KeeperError> {
    if state.pool == Pubkey::default()
        || state.master == Pubkey::default()
        || state.records.len() > MAX_JOURNAL_RECORDS
    {
        return Err(KeeperError::InvalidJournal("invalid header".into()));
    }
    let mut prev_seq: Option<u64> = None;
    for (idx, r) in state.records.iter().enumerate() {
        // Strictly allow repeated sequence ONLY when the earlier record was Superseded or Expired.
        if let Some(p) = prev_seq {
            let prev_stage = state.records[idx - 1].stage;
            let retry_allowed = matches!(
                prev_stage,
                JournalStage::Superseded | JournalStage::Expired
            );
            if r.sequence < p || (r.sequence == p && !retry_allowed) {
                return Err(KeeperError::InvalidJournal(format!(
                    "non-monotonic sequence {} after {}",
                    r.sequence, p
                )));
            }
        }
        prev_seq = Some(r.sequence);
        if r.signed_wire.is_empty() || r.signed_wire.len() > MAX_TX_WIRE_BYTES {
            return Err(KeeperError::InvalidJournal("invalid signed_wire len".into()));
        }
        if r.finalized_poststate_sha256.is_some() != (r.stage == JournalStage::Finalized) {
            return Err(KeeperError::InvalidJournal(
                "finalized_poststate_sha256 inconsistent with stage".into(),
            ));
        }
        if idx + 1 < state.records.len()
            && matches!(r.stage, JournalStage::Signed | JournalStage::Submitted)
        {
            return Err(KeeperError::InvalidJournal(
                "non-terminal record before tail".into(),
            ));
        }
    }
    Ok(())
}

fn encode_journal_state(state: &JournalState) -> Result<Vec<u8>, KeeperError> {
    validate_journal_state(state)?;
    let recs: Vec<Value> = state
        .records
        .iter()
        .map(|r| {
            json!({
                "sequence": r.sequence,
                "snapshot_slot": r.snapshot_slot,
                "lane_sequences": r.lane_sequences,
                "master_static_binding": hex_encode(&r.master_static_binding),
                "expected_global_root": hex_encode(&r.expected_global_root),
                "instruction_sha256": hex_encode(&r.instruction_sha256),
                "message_sha256": hex_encode(&r.message_sha256),
                "recent_blockhash": hex_encode(&r.recent_blockhash),
                "last_valid_block_height": r.last_valid_block_height,
                "transaction_signature": hex_encode(&r.transaction_signature),
                "signed_wire": hex_encode(&r.signed_wire),
                "stage": r.stage.as_str(),
                "created_at_ms": r.created_at_ms,
                "finalized_cu": r.finalized_cu,
                "finalized_poststate_sha256": r.finalized_poststate_sha256.as_ref().map(|d| hex_encode(d)),
            })
        })
        .collect();
    let payload = serde_json::to_vec(&json!({
        "magic": std::str::from_utf8(&JOURNAL_MAGIC).unwrap(),
        "version": JOURNAL_VERSION,
        "pool": state.pool.to_string(),
        "master": state.master.to_string(),
        "mint": state.mint.to_string(),
        "records": recs,
    }))
    .map_err(|e| KeeperError::SerializationFailed(e.to_string()))?;
    let checksum = journal_checksum(&payload);
    let wrapper = serde_json::to_vec(&json!({
        "magic": "ASJ24V1",
        "version": JOURNAL_VERSION,
        "sha256": hex_encode(&checksum),
        "payload": STANDARD.encode(&payload),
    }))
    .map_err(|e| KeeperError::SerializationFailed(e.to_string()))?;
    Ok(wrapper)
}

fn decode_journal_state(
    bytes: &[u8],
    expected_pool: Pubkey,
    expected_master: Pubkey,
    expected_mint: Pubkey,
) -> Result<JournalState, KeeperError> {
    let wrap: Value = serde_json::from_slice(bytes)
        .map_err(|e| KeeperError::InvalidJournal(format!("wrapper json: {e}")))?;
    if wrap.get("magic").and_then(Value::as_str) != Some("ASJ24V1")
        || wrap.get("version").and_then(Value::as_u64) != Some(JOURNAL_VERSION)
    {
        return Err(KeeperError::InvalidJournal("bad magic/version".into()));
    }
    let stored_hex = wrap
        .get("sha256")
        .and_then(Value::as_str)
        .ok_or_else(|| KeeperError::InvalidJournal("missing sha256".into()))?;
    let stored: [u8; 32] = hex_decode_fixed(stored_hex)
        .map_err(|e| KeeperError::InvalidJournal(format!("bad sha256 hex: {e}")))?;
    let payload_b64 = wrap
        .get("payload")
        .and_then(Value::as_str)
        .ok_or_else(|| KeeperError::InvalidJournal("missing payload".into()))?;
    let payload = STANDARD
        .decode(payload_b64)
        .map_err(|e| KeeperError::InvalidJournal(format!("bad payload b64: {e}")))?;
    if journal_checksum(&payload) != stored {
        return Err(KeeperError::InvalidJournal("checksum mismatch".into()));
    }
    let v: Value = serde_json::from_slice(&payload)
        .map_err(|e| KeeperError::InvalidJournal(format!("payload json: {e}")))?;
    if v.get("magic").and_then(Value::as_str) != Some("ASJ2")
        || v.get("version").and_then(Value::as_u64) != Some(JOURNAL_VERSION)
    {
        return Err(KeeperError::InvalidJournal(
            "bad inner magic/version".into(),
        ));
    }
    let pool = Pubkey::from_str(
        v.get("pool")
            .and_then(Value::as_str)
            .ok_or_else(|| KeeperError::InvalidJournal("missing pool".into()))?,
    )
    .map_err(|e| KeeperError::InvalidJournal(format!("bad pool: {e}")))?;
    let master = Pubkey::from_str(
        v.get("master")
            .and_then(Value::as_str)
            .ok_or_else(|| KeeperError::InvalidJournal("missing master".into()))?,
    )
    .map_err(|e| KeeperError::InvalidJournal(format!("bad master: {e}")))?;
    let mint = Pubkey::from_str(
        v.get("mint")
            .and_then(Value::as_str)
            .ok_or_else(|| KeeperError::InvalidJournal("missing mint".into()))?,
    )
    .map_err(|e| KeeperError::InvalidJournal(format!("bad mint: {e}")))?;
    if pool != expected_pool || master != expected_master || mint != expected_mint {
        return Err(KeeperError::InvalidJournal(
            "journal pool/master/mint mismatch".into(),
        ));
    }
    let arr = v
        .get("records")
        .and_then(Value::as_array)
        .ok_or_else(|| KeeperError::InvalidJournal("missing records".into()))?;
    let mut records = Vec::with_capacity(arr.len());
    for item in arr {
        let ls_arr = item
            .get("lane_sequences")
            .and_then(Value::as_array)
            .ok_or_else(|| KeeperError::InvalidJournal("missing lane_sequences".into()))?;
        if ls_arr.len() != POOL_V1_PAIR_FOREST_LANE_COUNT {
            return Err(KeeperError::InvalidJournal("lane_sequences len".into()));
        }
        let mut lane_sequences = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
        for (i, x) in ls_arr.iter().enumerate() {
            lane_sequences[i] = x
                .as_u64()
                .ok_or_else(|| KeeperError::InvalidJournal("bad lane seq".into()))?;
        }
        let wire_hex = item
            .get("signed_wire")
            .and_then(Value::as_str)
            .ok_or_else(|| KeeperError::InvalidJournal("missing signed_wire".into()))?;
        let signed_wire = v2_wallet_service::hex_decode(wire_hex)
            .map_err(|e| KeeperError::InvalidJournal(format!("bad signed_wire: {e}")))?;
        let finalized_poststate_sha256 = match item.get("finalized_poststate_sha256") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => Some(
                hex_decode_fixed(s)
                    .map_err(|e| KeeperError::InvalidJournal(format!("bad poststate: {e}")))?,
            ),
            Some(_) => {
                return Err(KeeperError::InvalidJournal(
                    "bad finalized_poststate_sha256".into(),
                ))
            }
        };
        let rec = JournalRecord {
            sequence: item
                .get("sequence")
                .and_then(Value::as_u64)
                .ok_or_else(|| KeeperError::InvalidJournal("missing sequence".into()))?,
            snapshot_slot: item
                .get("snapshot_slot")
                .and_then(Value::as_u64)
                .ok_or_else(|| KeeperError::InvalidJournal("missing snapshot_slot".into()))?,
            lane_sequences,
            master_static_binding: hex_decode_fixed(
                item.get("master_static_binding")
                    .and_then(Value::as_str)
                    .ok_or_else(|| KeeperError::InvalidJournal("missing binding".into()))?,
            )
            .map_err(|e| KeeperError::InvalidJournal(format!("bad binding: {e}")))?,
            expected_global_root: hex_decode_fixed(
                item.get("expected_global_root")
                    .and_then(Value::as_str)
                    .ok_or_else(|| KeeperError::InvalidJournal("missing root".into()))?,
            )
            .map_err(|e| KeeperError::InvalidJournal(format!("bad root: {e}")))?,
            instruction_sha256: hex_decode_fixed(
                item.get("instruction_sha256")
                    .and_then(Value::as_str)
                    .ok_or_else(|| KeeperError::InvalidJournal("missing ix hash".into()))?,
            )
            .map_err(|e| KeeperError::InvalidJournal(format!("bad ix hash: {e}")))?,
            message_sha256: hex_decode_fixed(
                item.get("message_sha256")
                    .and_then(Value::as_str)
                    .ok_or_else(|| KeeperError::InvalidJournal("missing msg hash".into()))?,
            )
            .map_err(|e| KeeperError::InvalidJournal(format!("bad msg hash: {e}")))?,
            recent_blockhash: hex_decode_fixed(
                item.get("recent_blockhash")
                    .and_then(Value::as_str)
                    .ok_or_else(|| KeeperError::InvalidJournal("missing blockhash".into()))?,
            )
            .map_err(|e| KeeperError::InvalidJournal(format!("bad blockhash: {e}")))?,
            last_valid_block_height: item
                .get("last_valid_block_height")
                .and_then(Value::as_u64)
                .ok_or_else(|| KeeperError::InvalidJournal("missing lvh".into()))?,
            transaction_signature: hex_decode_fixed(
                item.get("transaction_signature")
                    .and_then(Value::as_str)
                    .ok_or_else(|| KeeperError::InvalidJournal("missing sig".into()))?,
            )
            .map_err(|e| KeeperError::InvalidJournal(format!("bad sig: {e}")))?,
            signed_wire,
            stage: JournalStage::from_str(
                item.get("stage")
                    .and_then(Value::as_str)
                    .ok_or_else(|| KeeperError::InvalidJournal("missing stage".into()))?,
            )?,
            created_at_ms: item
                .get("created_at_ms")
                .and_then(Value::as_u64)
                .ok_or_else(|| KeeperError::InvalidJournal("missing created_at_ms".into()))?,
            finalized_cu: item.get("finalized_cu").and_then(Value::as_u64),
            finalized_poststate_sha256,
        };
        records.push(rec);
    }
    let state = JournalState {
        pool,
        master,
        mint,
        records,
    };
    validate_journal_state(&state)?;
    Ok(state)
}

pub struct DurableJournal {
    path: PathBuf,
    lock_path: PathBuf,
    state: JournalState,
}

impl DurableJournal {
    pub fn open(
        path: PathBuf,
        pool: Pubkey,
        master: Pubkey,
        mint: Pubkey,
    ) -> Result<Self, KeeperError> {
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        ensure_private_dir(parent).map_err(KeeperError::InvalidJournal)?;
        let lock_path = path.with_extension("lock");
        #[cfg(unix)]
        let _flock = v2_wallet_service::file_lock::FileLockGuard::lock_exclusive(&lock_path)
            .map_err(KeeperError::InvalidJournal)?;
        let state = match fs::read(&path) {
            Ok(bytes) => decode_journal_state(&bytes, pool, master, mint)?,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => JournalState {
                pool,
                master,
                mint,
                records: Vec::new(),
            },
            Err(e) => {
                return Err(KeeperError::InvalidJournal(format!(
                    "read {}: {e}",
                    path.display()
                )))
            }
        };
        Ok(Self {
            path,
            lock_path,
            state,
        })
    }

    pub fn pending(&self) -> Option<&JournalRecord> {
        self.state.records.last().filter(|r| {
            matches!(r.stage, JournalStage::Signed | JournalStage::Submitted)
        })
    }

    pub fn record_count(&self) -> usize {
        self.state.records.len()
    }

    fn persist(&self, candidate: JournalState) -> Result<JournalState, KeeperError> {
        #[cfg(unix)]
        let _flock = v2_wallet_service::file_lock::FileLockGuard::lock_exclusive(&self.lock_path)
            .map_err(KeeperError::InvalidJournal)?;
        let bytes = encode_journal_state(&candidate)?;
        durable_write(&self.path, &bytes).map_err(KeeperError::InvalidJournal)?;
        Ok(candidate)
    }

    pub fn append_signed(&mut self, rec: JournalRecord) -> Result<(), KeeperError> {
        if rec.stage != JournalStage::Signed || self.pending().is_some() {
            return Err(KeeperError::JournalConflict(
                "cannot append while pending or non-Signed".into(),
            ));
        }
        let mut candidate = self.state.clone();
        candidate.records.push(rec);
        self.state = self.persist(candidate)?;
        Ok(())
    }

    pub fn transition_last(
        &mut self,
        sequence: u64,
        expected: JournalStage,
        next: JournalStage,
        finalized: Option<(Option<u64>, [u8; 32])>,
    ) -> Result<(), KeeperError> {
        let mut candidate = self.state.clone();
        let rec = candidate
            .records
            .last_mut()
            .ok_or_else(|| KeeperError::JournalConflict("empty journal".into()))?;
        if rec.sequence != sequence || rec.stage != expected {
            return Err(KeeperError::JournalConflict(format!(
                "stage conflict seq={} stage={:?}",
                rec.sequence, rec.stage
            )));
        }
        rec.stage = next;
        if let Some((cu, poststate)) = finalized {
            rec.finalized_cu = cu;
            rec.finalized_poststate_sha256 = Some(poststate);
        }
        self.state = self.persist(candidate)?;
        Ok(())
    }
}

#[derive(Clone, Debug)]
struct ValidatedSnapshot {
    context_slot: u64,
    master: PoolV1PairForestMasterV1,
    lane_sequences: [u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
    global_root: Digest24,
}

/// Validates a coherent finalized master + 8-lane snapshot.
/// Mirrors V1 `lane_forest_checkpoint_operator_v2.rs:542-600`.
fn validate_snapshot(
    pool: Pubkey,
    expected_master: Pubkey,
    expected_mint: Pubkey,
    expected_lanes: &[Pubkey; POOL_V1_PAIR_FOREST_LANE_COUNT],
    snap: &CheckpointSnapshot,
) -> Result<ValidatedSnapshot, KeeperError> {
    if snap.master.address != expected_master
        || snap.master.owner != pool
        || snap.master.executable
    {
        return Err(KeeperError::InvalidSnapshot(
            "master address/owner/executable mismatch".into(),
        ));
    }
    let master = decode_pool_v1_pair_forest_master_v1(&snap.master.data)
        .map_err(|e| KeeperError::InvalidSnapshot(format!("master decode: {e:?}")))?;
    if master.identity.pool != expected_master.to_bytes()
        || master.identity.asset_mint != expected_mint.to_bytes()
        || master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK
    {
        return Err(KeeperError::InvalidSnapshot(
            "master identity/mint/lane_mask mismatch".into(),
        ));
    }
    let (derived_master, derived_bump) = pool_v1_pair_forest_master_address(&pool, &expected_mint);
    if derived_master != expected_master || master.bump != derived_bump {
        return Err(KeeperError::InvalidSnapshot("master PDA/bump mismatch".into()));
    }

    let mut lane_seqs = [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT];
    let mut lane_roots = [[aspis_core::field::M31::ZERO; 10]; POOL_V1_PAIR_FOREST_LANE_COUNT];
    for (i, acct) in snap.lanes.iter().enumerate() {
        if acct.address != expected_lanes[i] || acct.owner != pool || acct.executable {
            return Err(KeeperError::InvalidSnapshot(format!(
                "lane {i} address/owner/executable mismatch"
            )));
        }
        let lane = PairForestLaneState24::decode(&acct.data)
            .map_err(|_| KeeperError::InvalidSnapshot(format!("lane {i} decode failed")))?;
        if lane.master != expected_master.to_bytes() || lane.lane_id != i as u8 {
            return Err(KeeperError::InvalidSnapshot(format!(
                "lane {i} master/lane_id mismatch"
            )));
        }
        lane_seqs[i] = lane.tree.next_leaf_index;
        lane_roots[i] = lane.tree.root;
    }

    // No lane regression check (V1 lane_forest_checkpoint_operator_v2.rs:587-593).
    if lane_seqs
        .iter()
        .zip(master.last_checkpoint_lane_sequences)
        .any(|(cur, prev)| *cur < prev)
    {
        return Err(KeeperError::LaneRegression);
    }

    let global_root = pair_forest_global_root_24(&lane_roots);
    Ok(ValidatedSnapshot {
        context_slot: snap.context_slot,
        master,
        lane_sequences: lane_seqs,
        global_root,
    })
}

/// Skip-if-no-progress check (V1 lane_forest_checkpoint_operator_v2.rs:602-608, plus initial
/// checkpoint 0 when `!master.has_checkpoint` matching `setup_v2.rs:542`).
fn snapshot_needs_checkpoint(snap: &ValidatedSnapshot) -> bool {
    !snap.master.has_checkpoint
        || snap
            .lane_sequences
            .iter()
            .zip(snap.master.last_checkpoint_lane_sequences)
            .any(|(cur, prev)| *cur > prev)
}

/// Validates finalized post-state of both `master` and `checkpoint` PDAs.
/// Mirrors V1 `lane_forest_checkpoint_operator_v2.rs:676-736` and additionally checks the
/// `ASPF24C3` bump byte at offset `184` (`pool_v2_pin2.py:517`).
fn validate_finalized_confirmation(
    pool: Pubkey,
    master_addr: Pubkey,
    rec: &JournalRecord,
    master_acct: &AccountSnapshot,
    ckpt_acct: &AccountSnapshot,
) -> Result<[u8; 32], KeeperError> {
    if master_acct.address != master_addr
        || master_acct.owner != pool
        || master_acct.executable
        || ckpt_acct.owner != pool
        || ckpt_acct.executable
    {
        return Err(KeeperError::FinalizedStateMismatch(
            "account owner/address/executable mismatch".into(),
        ));
    }
    let post_master = decode_pool_v1_pair_forest_master_v1(&master_acct.data)
        .map_err(|e| KeeperError::FinalizedStateMismatch(format!("post master decode: {e:?}")))?;
    let (expected_ckpt, expected_bump) =
        pool_v1_pair_forest_checkpoint_address(&pool, &master_addr, rec.sequence);
    if ckpt_acct.address != expected_ckpt || ckpt_acct.data.len() != CHECKPOINT_ACCOUNT_24_BYTES {
        return Err(KeeperError::FinalizedStateMismatch(
            "checkpoint PDA or length mismatch".into(),
        ));
    }
    if ckpt_acct.data[184] != expected_bump {
        return Err(KeeperError::FinalizedStateMismatch(
            "checkpoint bump byte mismatch".into(),
        ));
    }
    let ckpt = PairForestCheckpoint24::decode(&ckpt_acct.data)
        .map_err(|_| KeeperError::FinalizedStateMismatch("checkpoint decode failed".into()))?;
    if master_static_binding(&post_master) != rec.master_static_binding
        || !post_master.has_checkpoint
        || post_master.next_checkpoint_sequence < rec.sequence.saturating_add(1)
        || ckpt.master != master_addr.to_bytes()
        || ckpt.deployment_domain != post_master.identity.deployment_domain
        || ckpt.sequence != rec.sequence
        || ckpt.bump != expected_bump
        || ckpt
            .lane_sequences
            .iter()
            .zip(rec.lane_sequences)
            .any(|(landed, observed)| *landed < observed)
    {
        return Err(KeeperError::FinalizedStateMismatch(
            "post-state fields mismatch".into(),
        ));
    }
    if post_master.next_checkpoint_sequence == rec.sequence.saturating_add(1)
        && ckpt.lane_sequences != post_master.last_checkpoint_lane_sequences
    {
        return Err(KeeperError::FinalizedStateMismatch(
            "master last_checkpoint_lane_sequences mismatch".into(),
        ));
    }
    // If no lane moved between snapshot and landing, the global root must match verbatim.
    if ckpt.lane_sequences == rec.lane_sequences
        && encode_digest24_raw(&ckpt.global_root) != rec.expected_global_root
    {
        return Err(KeeperError::FinalizedStateMismatch(
            "checkpoint global_root mismatch".into(),
        ));
    }
    let mut h = Sha256::new();
    h.update(master_acct.address.to_bytes());
    h.update(&master_acct.data);
    h.update(ckpt_acct.address.to_bytes());
    h.update(&ckpt_acct.data);
    Ok(h.finalize().into())
}

fn cu_limit_ix(limit: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&limit.to_le_bytes());
    Instruction {
        program_id: p(COMPUTE_BUDGET),
        accounts: vec![],
        data,
    }
}

fn cu_price_ix(micro_lamports: u64) -> Instruction {
    let mut data = vec![3u8];
    data.extend_from_slice(&micro_lamports.to_le_bytes());
    Instruction {
        program_id: p(COMPUTE_BUDGET),
        accounts: vec![],
        data,
    }
}

fn build_as2c_ix(
    pool: Pubkey,
    master: Pubkey,
    lanes: &[Pubkey; POOL_V1_PAIR_FOREST_LANE_COUNT],
    checkpoint: Pubkey,
    payer: Pubkey,
) -> Instruction {
    let mut accounts = Vec::with_capacity(12);
    accounts.push(AccountMeta::new(master, false));
    for lane in lanes {
        accounts.push(AccountMeta::new_readonly(*lane, false));
    }
    accounts.push(AccountMeta::new(checkpoint, false));
    accounts.push(AccountMeta::new(payer, true));
    accounts.push(AccountMeta::new_readonly(Pubkey::default(), false));
    Instruction {
        program_id: pool,
        accounts,
        data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
    }
}

fn build_unsigned_tx(
    ixs: &[Instruction],
    payer: Pubkey,
    blockhash: [u8; 32],
) -> Result<(Vec<u8>, Vec<u8>), KeeperError> {
    let bh = Hash::new_from_array(blockhash);
    let msg = VersionedMessage::V0(
        v0::Message::try_compile(&payer, ixs, &[], bh)
            .map_err(|e| KeeperError::SerializationFailed(format!("compile v0: {e:?}")))?,
    );
    let serialized_msg = msg.serialize();
    let mut unsigned_wire = Vec::with_capacity(1 + 64 + serialized_msg.len());
    unsigned_wire.push(1u8);
    unsigned_wire.extend_from_slice(&[0u8; 64]);
    unsigned_wire.extend_from_slice(&serialized_msg);
    if unsigned_wire.len() > MAX_TX_WIRE_BYTES {
        return Err(KeeperError::ImageTooLarge);
    }
    Ok((serialized_msg, unsigned_wire))
}

fn build_signed_wire(
    serialized_msg: &[u8],
    payer: Pubkey,
    sig_bytes: [u8; 64],
) -> Result<Vec<u8>, KeeperError> {
    let vk = ed25519_dalek::VerifyingKey::from_bytes(&payer.to_bytes())
        .map_err(|_| KeeperError::InvalidSignature)?;
    let sig = Ed25519Signature::from_bytes(&sig_bytes);
    vk.verify(serialized_msg, &sig)
        .map_err(|_| KeeperError::InvalidSignature)?;
    let mut wire = Vec::with_capacity(1 + 64 + serialized_msg.len());
    wire.push(1u8);
    wire.extend_from_slice(&sig_bytes);
    wire.extend_from_slice(serialized_msg);
    if wire.len() > MAX_TX_WIRE_BYTES {
        return Err(KeeperError::ImageTooLarge);
    }
    Ok(wire)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeeperOutcome {
    NoProgress {
        slot: u64,
        next_sequence: u64,
    },
    SubmittedAwaitingFinality {
        sequence: u64,
        signature: String,
    },
    Finalized {
        sequence: u64,
        signature: String,
        cu: Option<u64>,
    },
    Superseded {
        sequence: u64,
    },
    Expired {
        sequence: u64,
    },
}

impl KeeperOutcome {
    fn to_json(&self) -> Value {
        match self {
            Self::NoProgress {
                slot,
                next_sequence,
            } => json!({
                "outcome": "no_progress",
                "slot": slot,
                "next_sequence": next_sequence,
            }),
            Self::SubmittedAwaitingFinality {
                sequence,
                signature,
            } => json!({
                "outcome": "submitted_awaiting_finality",
                "sequence": sequence,
                "signature": signature,
            }),
            Self::Finalized {
                sequence,
                signature,
                cu,
            } => json!({
                "outcome": "finalized",
                "sequence": sequence,
                "signature": signature,
                "cu": cu,
            }),
            Self::Superseded { sequence } => json!({
                "outcome": "superseded",
                "sequence": sequence,
            }),
            Self::Expired { sequence } => json!({
                "outcome": "expired",
                "sequence": sequence,
            }),
        }
    }
}

#[derive(Clone, Debug)]
pub struct KeeperParams {
    pub pool: Pubkey,
    pub mint: Pubkey,
    pub master: Pubkey,
    pub lanes: [Pubkey; POOL_V1_PAIR_FOREST_LANE_COUNT],
    pub expected_genesis: Option<String>,
    pub cu_limit: u32,
    pub cu_price_micro_lamports: u64,
    pub confirm_timeout_ms: u64,
}

impl KeeperParams {
    pub fn new(
        pool: Pubkey,
        mint: Pubkey,
        expected_genesis: Option<String>,
        cu_limit: u32,
        cu_price_micro_lamports: u64,
        confirm_timeout_ms: u64,
    ) -> Result<Self, KeeperError> {
        let max_priority = (u128::from(cu_limit) * u128::from(cu_price_micro_lamports)) / 1_000_000;
        if cu_limit == 0 || cu_limit > STRICT_CU_LIMIT || max_priority > u128::from(MAX_PRIORITY_LAMPORTS)
        {
            return Err(KeeperError::InvalidSnapshot(
                "compute budget out of bounds".into(),
            ));
        }
        let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
        let lanes: [Pubkey; POOL_V1_PAIR_FOREST_LANE_COUNT] = core::array::from_fn(|i| {
            pool_v1_pair_forest_lane_address(&pool, &master, i as u8)
                .unwrap()
                .0
        });
        Ok(Self {
            pool,
            mint,
            master,
            lanes,
            expected_genesis,
            cu_limit,
            cu_price_micro_lamports,
            confirm_timeout_ms,
        })
    }
}

fn check_submitted_pending<R: KeeperRpc>(
    params: &KeeperParams,
    rpc: &R,
    journal: &mut DurableJournal,
) -> Result<Option<KeeperOutcome>, KeeperError> {
    let rec = match journal.pending() {
        Some(r) if r.stage == JournalStage::Submitted => r.clone(),
        _ => return Ok(None),
    };
    let ckpt_addr =
        pool_v1_pair_forest_checkpoint_address(&params.pool, &params.master, rec.sequence).0;
    match rpc.confirm_finalized(rec.transaction_signature, params.pool, params.master, ckpt_addr)? {
        ConfirmationState::Finalized {
            cu,
            master,
            checkpoint,
        } => {
            let poststate = validate_finalized_confirmation(
                params.pool,
                params.master,
                &rec,
                &master,
                &checkpoint,
            )?;
            journal.transition_last(
                rec.sequence,
                JournalStage::Submitted,
                JournalStage::Finalized,
                Some((cu, poststate)),
            )?;
            Ok(Some(KeeperOutcome::Finalized {
                sequence: rec.sequence,
                signature: encode_base58(&rec.transaction_signature),
                cu,
            }))
        }
        ConfirmationState::Failed(err_msg) => {
            // Check whether another operator published this sequence; otherwise mark Expired
            // so the next tick may plan a fresh checkpoint safely.
            let snap = rpc.fetch_snapshot(params.pool, params.master, &params.lanes)?;
            let valid = validate_snapshot(
                params.pool,
                params.master,
                params.mint,
                &params.lanes,
                &snap,
            )?;
            let next_stage = if valid.master.next_checkpoint_sequence != rec.sequence {
                JournalStage::Superseded
            } else {
                JournalStage::Expired
            };
            journal.transition_last(rec.sequence, JournalStage::Submitted, next_stage, None)?;
            if next_stage == JournalStage::Superseded {
                Ok(Some(KeeperOutcome::Superseded {
                    sequence: rec.sequence,
                }))
            } else {
                Err(KeeperError::FinalizedExecutionFailed(err_msg))
            }
        }
        ConfirmationState::Pending => {
            // Check whether another operator already superseded this sequence or whether
            // the blockhash has expired before holding the pending slot forever.
            let snap = rpc.fetch_snapshot(params.pool, params.master, &params.lanes)?;
            let valid = validate_snapshot(
                params.pool,
                params.master,
                params.mint,
                &params.lanes,
                &snap,
            )?;
            if valid.master.next_checkpoint_sequence != rec.sequence {
                journal.transition_last(
                    rec.sequence,
                    JournalStage::Submitted,
                    JournalStage::Superseded,
                    None,
                )?;
                return Ok(Some(KeeperOutcome::Superseded {
                    sequence: rec.sequence,
                }));
            }
            let height = rpc.fetch_block_height()?;
            let expired = if height > rec.last_valid_block_height {
                true
            } else {
                !rpc.is_blockhash_valid(rec.recent_blockhash)?
            };
            if expired {
                journal.transition_last(
                    rec.sequence,
                    JournalStage::Submitted,
                    JournalStage::Expired,
                    None,
                )?;
                return Ok(Some(KeeperOutcome::Expired {
                    sequence: rec.sequence,
                }));
            }
            Ok(Some(KeeperOutcome::SubmittedAwaitingFinality {
                sequence: rec.sequence,
                signature: encode_base58(&rec.transaction_signature),
            }))
        }
    }
}

/// Executes one checkpoint reconciliation/submission step.
/// Mirrors V1 `run_pair_forest_checkpoint_once_v2` (`lane_forest_checkpoint_operator_v2.rs:794-905`).
pub fn run_once<R: KeeperRpc, S: KeeperSigner>(
    params: &KeeperParams,
    rpc: &R,
    signer: &S,
    journal: &mut DurableJournal,
) -> Result<KeeperOutcome, KeeperError> {
    let payer = signer.fee_payer();
    if payer == Pubkey::default() {
        return Err(KeeperError::WrongPayer);
    }
    if let Some(exp) = &params.expected_genesis {
        rpc.verify_genesis(exp)?;
    }
    if let Some(outcome) = check_submitted_pending(params, rpc, journal)? {
        return Ok(outcome);
    }
    let snap = rpc.fetch_snapshot(params.pool, params.master, &params.lanes)?;
    let valid = validate_snapshot(
        params.pool,
        params.master,
        params.mint,
        &params.lanes,
        &snap,
    )?;

    // If a Signed-but-not-Submitted record exists, never rebuild or re-sign it;
    // either mark it Superseded if sequence moved, or submit the exact stored wire.
    if let Some(rec) = journal.pending().cloned() {
        if rec.stage != JournalStage::Signed {
            return Err(KeeperError::JournalConflict(
                "unexpected pending stage".into(),
            ));
        }
        if valid.master.next_checkpoint_sequence != rec.sequence {
            journal.transition_last(
                rec.sequence,
                JournalStage::Signed,
                JournalStage::Superseded,
                None,
            )?;
            return Ok(KeeperOutcome::Superseded {
                sequence: rec.sequence,
            });
        }
        let submitted = rpc.submit_tx(&rec.signed_wire)?;
        if submitted != rec.transaction_signature {
            return Err(KeeperError::SubmissionMismatch);
        }
        journal.transition_last(
            rec.sequence,
            JournalStage::Signed,
            JournalStage::Submitted,
            None,
        )?;
        return check_submitted_pending(params, rpc, journal)?
            .ok_or_else(|| KeeperError::JournalConflict("missing pending after submit".into()));
    }

    if !snapshot_needs_checkpoint(&valid) {
        return Ok(KeeperOutcome::NoProgress {
            slot: valid.context_slot,
            next_sequence: valid.master.next_checkpoint_sequence,
        });
    }

    let sequence = valid.master.next_checkpoint_sequence;
    let ckpt_addr = pool_v1_pair_forest_checkpoint_address(&params.pool, &params.master, sequence).0;
    let as2c = build_as2c_ix(params.pool, params.master, &params.lanes, ckpt_addr, payer);
    let instruction_sha256 = sha256_bytes(&as2c.data);
    let mut ixs = vec![cu_limit_ix(params.cu_limit)];
    if params.cu_price_micro_lamports > 0 {
        ixs.push(cu_price_ix(params.cu_price_micro_lamports));
    }
    ixs.push(as2c);

    let bh = rpc.fetch_blockhash()?;
    if bh.context_slot < valid.context_slot {
        return Err(KeeperError::InvalidSnapshot(
            "blockhash slot older than snapshot".into(),
        ));
    }
    if bh.block_height > bh.last_valid_block_height {
        return Err(KeeperError::BlockhashExpired);
    }

    let (serialized_msg, _unsigned_wire) = build_unsigned_tx(&ixs, payer, bh.blockhash)?;
    let message_sha256 = sha256_bytes(&serialized_msg);

    // Sign and verify Ed25519 signature locally before simulation, journaling, and submission.
    // Signing in memory has zero external side effects; simulating the signed wire also passes
    // strict validators / LiteSVM servers that enforce signature verification on simulateTransaction.
    let sig_bytes = signer.sign_message(&serialized_msg)?;
    let signed_wire = build_signed_wire(&serialized_msg, payer, sig_bytes)?;

    // Pre-journal simulation (V1 lane_forest_checkpoint_operator_v2.rs:866-874).
    let _sim_cu = rpc.simulate_tx(&signed_wire)?;

    // Durably persist Signed wire BEFORE sendTransaction.
    journal.append_signed(JournalRecord {
        sequence,
        snapshot_slot: valid.context_slot,
        lane_sequences: valid.lane_sequences,
        master_static_binding: master_static_binding(&valid.master),
        expected_global_root: encode_digest24_raw(&valid.global_root),
        instruction_sha256,
        message_sha256,
        recent_blockhash: bh.blockhash,
        last_valid_block_height: bh.last_valid_block_height,
        transaction_signature: sig_bytes,
        signed_wire: signed_wire.clone(),
        stage: JournalStage::Signed,
        created_at_ms: unix_time_ms(),
        finalized_cu: None,
        finalized_poststate_sha256: None,
    })?;

    let submitted = rpc.submit_tx(&signed_wire)?;
    if submitted != sig_bytes {
        return Err(KeeperError::SubmissionMismatch);
    }
    journal.transition_last(sequence, JournalStage::Signed, JournalStage::Submitted, None)?;

    check_submitted_pending(params, rpc, journal)?
        .ok_or_else(|| KeeperError::JournalConflict("missing pending after submit".into()))
}

fn decode_account_entry(addr: Pubkey, val: &Value) -> Result<AccountSnapshot, KeeperError> {
    if val.is_null() {
        return Err(KeeperError::InvalidSnapshot(format!(
            "account {addr} missing"
        )));
    }
    let owner = Pubkey::from_str(
        val["owner"]
            .as_str()
            .ok_or_else(|| KeeperError::InvalidSnapshot(format!("account {addr} owner missing")))?,
    )
    .map_err(|e| KeeperError::InvalidSnapshot(format!("account {addr} bad owner: {e}")))?;
    let executable = val["executable"].as_bool().unwrap_or(false);
    let b64 = val["data"][0]
        .as_str()
        .ok_or_else(|| KeeperError::InvalidSnapshot(format!("account {addr} data missing")))?;
    let data = STANDARD
        .decode(b64)
        .map_err(|e| KeeperError::InvalidSnapshot(format!("account {addr} b64: {e}")))?;
    Ok(AccountSnapshot {
        address: addr,
        owner,
        executable,
        data,
    })
}

fn decode_b58_sig(s: &str) -> Result<[u8; 64], KeeperError> {
    const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let zeros = s.bytes().take_while(|&b| b == b'1').count();
    let mut out = Vec::<u8>::new();
    for b in s.bytes() {
        let Some(pos) = ALPHABET.iter().position(|&c| c == b) else {
            return Err(KeeperError::RpcFailed("invalid base58 sig char".into()));
        };
        let mut carry = pos as u32;
        for d in out.iter_mut() {
            carry += u32::from(*d) * 58;
            *d = (carry & 0xff) as u8;
            carry >>= 8;
        }
        while carry > 0 {
            out.push((carry & 0xff) as u8);
            carry >>= 8;
        }
    }
    let mut res = vec![0u8; zeros];
    res.extend(out.into_iter().rev());
    res.try_into()
        .map_err(|_| KeeperError::RpcFailed("base58 sig len != 64".into()))
}

struct HttpKeeperRpc {
    endpoint: String,
}

impl KeeperRpc for HttpKeeperRpc {
    fn verify_genesis(&self, expected: &str) -> Result<(), KeeperError> {
        let actual = rpc_call(&self.endpoint, "getGenesisHash", json!([]))
            .map_err(KeeperError::RpcFailed)?;
        if actual.as_str() != Some(expected) {
            return Err(KeeperError::GenesisMismatch);
        }
        Ok(())
    }

    fn fetch_snapshot(
        &self,
        _pool: Pubkey,
        master: Pubkey,
        lanes: &[Pubkey; POOL_V1_PAIR_FOREST_LANE_COUNT],
    ) -> Result<CheckpointSnapshot, KeeperError> {
        let mut keys = Vec::with_capacity(9);
        keys.push(master.to_string());
        for l in lanes {
            keys.push(l.to_string());
        }
        let resp = rpc_call(
            &self.endpoint,
            "getMultipleAccounts",
            json!([keys, {"encoding": "base64", "commitment": "finalized"}]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let slot = resp["context"]["slot"].as_u64().unwrap_or(0);
        let vals = resp["value"]
            .as_array()
            .filter(|a| a.len() == 9)
            .ok_or_else(|| KeeperError::InvalidSnapshot("getMultipleAccounts len != 9".into()))?;
        let master_acct = decode_account_entry(master, &vals[0])?;
        let mut lane_vec = Vec::with_capacity(POOL_V1_PAIR_FOREST_LANE_COUNT);
        for (i, l) in lanes.iter().enumerate() {
            lane_vec.push(decode_account_entry(*l, &vals[i + 1])?);
        }
        let lane_accts: [AccountSnapshot; POOL_V1_PAIR_FOREST_LANE_COUNT] = lane_vec
            .try_into()
            .map_err(|_| KeeperError::InvalidSnapshot("lanes array conversion".into()))?;
        Ok(CheckpointSnapshot {
            context_slot: slot,
            master: master_acct,
            lanes: lane_accts,
        })
    }

    fn fetch_blockhash(&self) -> Result<BlockhashSnapshot, KeeperError> {
        let resp = rpc_call(
            &self.endpoint,
            "getLatestBlockhash",
            json!([{"commitment": "finalized"}]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let slot = resp["context"]["slot"].as_u64().unwrap_or(0);
        let bh_s = resp["value"]["blockhash"]
            .as_str()
            .ok_or_else(|| KeeperError::RpcFailed("missing blockhash".into()))?;
        let bh = Hash::from_str(bh_s)
            .map_err(|e| KeeperError::RpcFailed(format!("bad blockhash: {e}")))?;
        let lvh = resp["value"]["lastValidBlockHeight"]
            .as_u64()
            .ok_or_else(|| KeeperError::RpcFailed("missing lastValidBlockHeight".into()))?;
        let block_height = self.fetch_block_height()?;
        Ok(BlockhashSnapshot {
            context_slot: slot,
            block_height,
            last_valid_block_height: lvh,
            blockhash: bh.to_bytes(),
        })
    }

    fn fetch_block_height(&self) -> Result<u64, KeeperError> {
        let resp = rpc_call(
            &self.endpoint,
            "getBlockHeight",
            json!([{"commitment": "finalized"}]),
        )
        .map_err(KeeperError::RpcFailed)?;
        resp.as_u64()
            .ok_or_else(|| KeeperError::RpcFailed("bad block height".into()))
    }

    fn is_blockhash_valid(&self, blockhash: [u8; 32]) -> Result<bool, KeeperError> {
        let bh = Hash::new_from_array(blockhash).to_string();
        let resp = rpc_call(
            &self.endpoint,
            "isBlockhashValid",
            json!([bh, {"commitment": "finalized"}]),
        )
        .map_err(KeeperError::RpcFailed)?;
        Ok(resp["value"].as_bool().unwrap_or(true))
    }

    fn simulate_tx(&self, wire: &[u8]) -> Result<Option<u64>, KeeperError> {
        let resp = rpc_call(
            &self.endpoint,
            "simulateTransaction",
            json!([
                STANDARD.encode(wire),
                {
                    "encoding": "base64",
                    "commitment": "finalized",
                    "sigVerify": true,
                    "replaceRecentBlockhash": false
                }
            ]),
        )
        .map_err(|e| KeeperError::SimulationFailed(e))?;
        if !resp["value"]["err"].is_null() {
            return Err(KeeperError::SimulationFailed(resp["value"]["err"].to_string()));
        }
        Ok(resp["value"]["unitsConsumed"].as_u64())
    }

    fn submit_tx(&self, wire: &[u8]) -> Result<[u8; 64], KeeperError> {
        let resp = rpc_call(
            &self.endpoint,
            "sendTransaction",
            json!([
                STANDARD.encode(wire),
                {"encoding": "base64", "preflightCommitment": "finalized", "maxRetries": 5}
            ]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let sig_s = resp
            .as_str()
            .ok_or_else(|| KeeperError::RpcFailed("missing signature".into()))?;
        decode_b58_sig(sig_s)
    }

    fn confirm_finalized(
        &self,
        sig: [u8; 64],
        _pool: Pubkey,
        master: Pubkey,
        checkpoint: Pubkey,
    ) -> Result<ConfirmationState, KeeperError> {
        let sig_s = encode_base58(&sig);
        let st = rpc_call(
            &self.endpoint,
            "getSignatureStatuses",
            json!([[sig_s], {"searchTransactionHistory": true}]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let row = &st["value"][0];
        if row.is_null() {
            return Ok(ConfirmationState::Pending);
        }
        if !row["err"].is_null() {
            return Ok(ConfirmationState::Failed(row["err"].to_string()));
        }
        if row["confirmationStatus"].as_str() != Some("finalized") {
            return Ok(ConfirmationState::Pending);
        }
        let tx = rpc_call(
            &self.endpoint,
            "getTransaction",
            json!([sig_s, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let cu = tx["meta"]["computeUnitsConsumed"].as_u64();
        let accts = rpc_call(
            &self.endpoint,
            "getMultipleAccounts",
            json!([[master.to_string(), checkpoint.to_string()], {"encoding": "base64", "commitment": "finalized"}]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let vals = accts["value"]
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| KeeperError::InvalidSnapshot("post-state len != 2".into()))?;
        let master_acct = decode_account_entry(master, &vals[0])?;
        let ckpt_acct = decode_account_entry(checkpoint, &vals[1])?;
        Ok(ConfirmationState::Finalized {
            cu,
            master: master_acct,
            checkpoint: ckpt_acct,
        })
    }
}

#[derive(Default)]
struct HealthMetrics {
    ticks: u64,
    total_finalized: u64,
    total_no_progress: u64,
    total_superseded: u64,
    total_expired: u64,
    total_errors: u64,
    last_sequence: Option<u64>,
    last_cu: Option<u64>,
    pending: bool,
    last_error: Option<String>,
}

fn spawn_health_server(listen: String, metrics: Arc<Mutex<HealthMetrics>>) {
    thread::spawn(move || {
        let Ok(listener) = TcpListener::bind(&listen) else {
            return;
        };
        for mut stream in listener.incoming().flatten() {
            let Some((method, path, _)) = read_http_request(&mut stream, 4_096) else {
                continue;
            };
            if method == "GET" && path == "/health" {
                let body = {
                    let m = metrics.lock().unwrap();
                    json!({
                        "status": "ok",
                        "ticks": m.ticks,
                        "total_finalized": m.total_finalized,
                        "total_no_progress": m.total_no_progress,
                        "total_superseded": m.total_superseded,
                        "total_expired": m.total_expired,
                        "total_errors": m.total_errors,
                        "last_sequence": m.last_sequence,
                        "last_cu": m.last_cu,
                        "pending": m.pending,
                        "last_error": m.last_error,
                    })
                    .to_string()
                };
                respond(&mut stream, 200, "application/json", body.as_bytes());
            } else {
                respond(
                    &mut stream,
                    404,
                    "application/json",
                    br#"{"error":"not found"}"#,
                );
            }
        }
    });
}

fn run_once_with_wait(
    params: &KeeperParams,
    rpc: &HttpKeeperRpc,
    signer: &Ed25519KeeperSigner,
    journal: &mut DurableJournal,
) -> Result<KeeperOutcome, KeeperError> {
    let start = unix_time_ms();
    loop {
        let out = run_once(params, rpc, signer, journal)?;
        match out {
            KeeperOutcome::SubmittedAwaitingFinality { .. }
                if unix_time_ms().saturating_sub(start) < params.confirm_timeout_ms =>
            {
                thread::sleep(Duration::from_millis(200));
            }
            other => return Ok(other),
        }
    }
}

fn load_config(path: &Path) -> Result<(KeeperParams, HttpKeeperRpc, Ed25519KeeperSigner, PathBuf, u64, Option<String>, Option<u64>), String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read cfg: {e}"))?;
    let v: Value = serde_json::from_str(&raw).map_err(|e| format!("parse cfg: {e}"))?;
    let rpc_url = v["rpc_url"]
        .as_str()
        .ok_or("rpc_url required")?
        .to_string();
    let pool = p(v["pool"].as_str().ok_or("pool required")?);
    let mint = v
        .get("mint")
        .and_then(Value::as_str)
        .map(p)
        .unwrap_or(NATIVE_SOL_ASSET_MINT);
    let payer_path = v["payer_key_path"]
        .as_str()
        .ok_or("payer_key_path required")?;
    let journal_path = PathBuf::from(
        v["journal_path"]
            .as_str()
            .ok_or("journal_path required")?,
    );
    let expected_genesis = v
        .get("expected_genesis")
        .and_then(Value::as_str)
        .map(ToString::to_string);
    let cu_limit = v
        .get("cu_limit")
        .and_then(Value::as_u64)
        .unwrap_or(u64::from(DEFAULT_MIN_CU_LIMIT)) as u32;
    let cu_price = v
        .get("cu_price_micro_lamports")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let confirm_timeout_ms = v
        .get("confirm_timeout_ms")
        .and_then(Value::as_u64)
        .unwrap_or(60_000);
    let interval_ms = v
        .get("interval_ms")
        .and_then(Value::as_u64)
        .unwrap_or(DEFAULT_INTERVAL_MS);
    let health_listen = v
        .get("health_listen")
        .and_then(Value::as_str)
        .map(ToString::to_string);
    let max_ticks = v.get("max_ticks").and_then(Value::as_u64);
    let params = KeeperParams::new(
        pool,
        mint,
        expected_genesis,
        cu_limit,
        cu_price,
        confirm_timeout_ms,
    )
    .map_err(|e| e.to_string())?;
    let signer = Ed25519KeeperSigner(load_key(Path::new(payer_path)));
    Ok((
        params,
        HttpKeeperRpc { endpoint: rpc_url },
        signer,
        journal_path,
        interval_ms,
        health_listen,
        max_ticks,
    ))
}

#[cfg(unix)]
extern "C" {
    fn signal(sig: i32, handler: extern "C" fn(i32)) -> usize;
}
static STOP_FLAG: AtomicBool = AtomicBool::new(false);
extern "C" fn on_signal(_sig: i32) {
    STOP_FLAG.store(true, Ordering::SeqCst);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 || !matches!(args[1].as_str(), "once" | "run") {
        eprintln!("usage: keeper_v2 <once|run> <config.json>");
        std::process::exit(2);
    }
    let mode = args[1].as_str();
    let cfg_path = Path::new(&args[2]);
    let (params, rpc, signer, journal_path, interval_ms, health_listen, max_ticks) =
        match load_config(cfg_path) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("keeper_v2 config error: {e}");
                std::process::exit(1);
            }
        };
    let mut journal = match DurableJournal::open(journal_path, params.pool, params.master, params.mint) {
        Ok(j) => j,
        Err(e) => {
            eprintln!("keeper_v2 journal error: {e}");
            std::process::exit(1);
        }
    };

    if mode == "once" {
        match run_once_with_wait(&params, &rpc, &signer, &mut journal) {
            Ok(out) => {
                println!("{}", out.to_json());
                std::process::exit(0);
            }
            Err(e) => {
                eprintln!("keeper_v2 once error: {e}");
                std::process::exit(1);
            }
        }
    }

    #[cfg(unix)]
    unsafe {
        signal(15, on_signal); // SIGTERM
        signal(2, on_signal); // SIGINT
    }

    let metrics = Arc::new(Mutex::new(HealthMetrics {
        pending: journal.pending().is_some(),
        ..Default::default()
    }));
    if let Some(listen) = health_listen {
        spawn_health_server(listen, metrics.clone());
    }
    eprintln!("keeper_v2 running for pool {} master {}", params.pool, params.master);
    let mut ticks = 0u64;
    while !STOP_FLAG.load(Ordering::SeqCst) {
        let res = run_once_with_wait(&params, &rpc, &signer, &mut journal);
        {
            let mut m = metrics.lock().unwrap();
            m.ticks += 1;
            m.pending = journal.pending().is_some();
            match &res {
                Ok(KeeperOutcome::Finalized { sequence, cu, .. }) => {
                    m.total_finalized += 1;
                    m.last_sequence = Some(*sequence);
                    m.last_cu = *cu;
                    m.last_error = None;
                }
                Ok(KeeperOutcome::NoProgress { next_sequence, .. }) => {
                    m.total_no_progress += 1;
                    if *next_sequence > 0 {
                        m.last_sequence = Some(next_sequence - 1);
                    }
                    m.last_error = None;
                }
                Ok(KeeperOutcome::Superseded { .. }) => {
                    m.total_superseded += 1;
                    m.last_error = None;
                }
                Ok(KeeperOutcome::Expired { .. }) => {
                    m.total_expired += 1;
                    m.last_error = None;
                }
                Ok(KeeperOutcome::SubmittedAwaitingFinality { .. }) => {}
                Err(e) => {
                    m.total_errors += 1;
                    m.last_error = Some(e.to_string());
                }
            }
        }
        ticks += 1;
        if let Some(limit) = max_ticks {
            if ticks >= limit {
                break;
            }
        }
        let deadline = unix_time_ms().saturating_add(interval_ms);
        while !STOP_FLAG.load(Ordering::SeqCst) && unix_time_ms() < deadline {
            thread::sleep(Duration::from_millis(50));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::f5w24_types::{
        IncrementalMerkleTree24, LANE_ACCOUNT_24_VERSION, MAGIC_CHECKPOINT_24, MAGIC_LANE_24,
        ROOT_PAGE_24_CAPACITY,
    };
    use aspis_statement::pool_v1::{
        encode_pool_v1_pair_forest_master_v1, PoolIdentityV1, VerifierPolicyV1,
    };
    use aspis_statement::poseidon24::PAIR_EMPTY_ROOTS_24;
    use std::cell::RefCell;

    fn unique_tmp(label: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "aspis-keeper-v2-test-{label}-{}-{}",
            std::process::id(),
            unix_time_ms()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn make_master(
        pool: Pubkey,
        mint: Pubkey,
        has_checkpoint: bool,
        next_seq: u64,
        last_seqs: [u64; 8],
    ) -> AccountSnapshot {
        let (master_pk, bump) = pool_v1_pair_forest_master_address(&pool, &mint);
        let m = PoolV1PairForestMasterV1 {
            bump,
            vault_authority_bump: 0,
            initialized_lane_mask: POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
            has_checkpoint,
            next_checkpoint_sequence: next_seq,
            last_checkpoint_lane_sequences: last_seqs,
            identity: PoolIdentityV1 {
                pool: master_pk.to_bytes(),
                asset_mint: mint.to_bytes(),
                token_program: aspis_pool::NATIVE_SOL_TOKEN_PROGRAM_ID.to_bytes(),
                asset_id: M31(1),
                deployment_domain: [0x55; 32],
            },
            verifier_policy: VerifierPolicyV1 {
                flags: 0,
                registry_program: Pubkey::new_from_array([0x44; 32]).to_bytes(),
                registry_authority: Pubkey::new_from_array([0x45; 32]).to_bytes(),
                policy_binding: [7u8; 32],
            },
        };
        let bytes = encode_pool_v1_pair_forest_master_v1(&m).unwrap();
        AccountSnapshot {
            address: master_pk,
            owner: pool,
            executable: false,
            data: bytes.to_vec(),
        }
    }

    fn make_lane(pool: Pubkey, master_pk: Pubkey, lane_id: u8, next_leaf_index: u64) -> AccountSnapshot {
        let (lane_pk, bump) = pool_v1_pair_forest_lane_address(&pool, &master_pk, lane_id).unwrap();
        let mut tree = IncrementalMerkleTree24::empty();
        for i in 0..next_leaf_index {
            let mut leaf = [M31::ZERO; 10];
            leaf[0] = M31((u32::from(lane_id) << 8) + i as u32 + 1);
            tree = tree.append_one(leaf).unwrap().0;
        }
        let state = PairForestLaneState24 {
            master: master_pk.to_bytes(),
            lane_id,
            bump,
            tree,
        };
        let encoded = state.encode();
        assert_eq!(&encoded[0..8], MAGIC_LANE_24);
        assert_eq!(encoded[8], LANE_ACCOUNT_24_VERSION);
        let _ = ROOT_PAGE_24_CAPACITY;
        AccountSnapshot {
            address: lane_pk,
            owner: pool,
            executable: false,
            data: encoded.to_vec(),
        }
    }

    fn make_checkpoint(
        pool: Pubkey,
        master_pk: Pubkey,
        seq: u64,
        lane_seqs: [u64; 8],
        root: Digest24,
    ) -> AccountSnapshot {
        let (ckpt_pk, bump) = pool_v1_pair_forest_checkpoint_address(&pool, &master_pk, seq);
        let out = PairForestCheckpoint24 {
            master: master_pk.to_bytes(),
            deployment_domain: [0x55; 32],
            sequence: seq,
            global_root: root,
            lane_sequences: lane_seqs,
            bump,
        }
        .encode();
        assert_eq!(&out[0..8], MAGIC_CHECKPOINT_24);
        AccountSnapshot {
            address: ckpt_pk,
            owner: pool,
            executable: false,
            data: out.to_vec(),
        }
    }

    struct MockRpc {
        genesis: String,
        snapshot: RefCell<CheckpointSnapshot>,
        blockhash: BlockhashSnapshot,
        block_height: RefCell<u64>,
        bh_valid: bool,
        sim_err: Option<String>,
        submit_calls: RefCell<Vec<Vec<u8>>>,
        sign_override: Option<[u8; 64]>,
        confirmation: RefCell<ConfirmationState>,
    }

    impl KeeperRpc for MockRpc {
        fn verify_genesis(&self, expected: &str) -> Result<(), KeeperError> {
            if self.genesis != expected {
                Err(KeeperError::GenesisMismatch)
            } else {
                Ok(())
            }
        }
        fn fetch_snapshot(
            &self,
            _pool: Pubkey,
            _master: Pubkey,
            _lanes: &[Pubkey; 8],
        ) -> Result<CheckpointSnapshot, KeeperError> {
            Ok(self.snapshot.borrow().clone())
        }
        fn fetch_blockhash(&self) -> Result<BlockhashSnapshot, KeeperError> {
            Ok(self.blockhash)
        }
        fn fetch_block_height(&self) -> Result<u64, KeeperError> {
            Ok(*self.block_height.borrow())
        }
        fn is_blockhash_valid(&self, _bh: [u8; 32]) -> Result<bool, KeeperError> {
            Ok(self.bh_valid)
        }
        fn simulate_tx(&self, _wire: &[u8]) -> Result<Option<u64>, KeeperError> {
            if let Some(e) = &self.sim_err {
                Err(KeeperError::SimulationFailed(e.clone()))
            } else {
                Ok(Some(265_639))
            }
        }
        fn submit_tx(&self, wire: &[u8]) -> Result<[u8; 64], KeeperError> {
            self.submit_calls.borrow_mut().push(wire.to_vec());
            if let Some(s) = self.sign_override {
                return Ok(s);
            }
            Ok(wire[1..65].try_into().unwrap())
        }
        fn confirm_finalized(
            &self,
            _sig: [u8; 64],
            _pool: Pubkey,
            _master: Pubkey,
            _checkpoint: Pubkey,
        ) -> Result<ConfirmationState, KeeperError> {
            Ok(self.confirmation.borrow().clone())
        }
    }

    fn base_setup(has_cp: bool, next_seq: u64, last_seqs: [u64; 8], live_seqs: [u64; 8]) -> (KeeperParams, CheckpointSnapshot, Digest24) {
        let pool = Pubkey::new_from_array([0x41; 32]);
        let mint = NATIVE_SOL_ASSET_MINT;
        let params = KeeperParams::new(pool, mint, Some("gen1".into()), STRICT_CU_LIMIT, 0, 1000).unwrap();
        let master = make_master(pool, mint, has_cp, next_seq, last_seqs);
        let lanes: [AccountSnapshot; 8] = core::array::from_fn(|i| make_lane(pool, params.master, i as u8, live_seqs[i]));
        let lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
            PairForestLaneState24::decode(&lanes[i].data).unwrap().tree.root
        });
        let root = pair_forest_global_root_24(&lane_roots);
        let _ = PAIR_EMPTY_ROOTS_24;
        let snap = CheckpointSnapshot {
            context_slot: 100,
            master,
            lanes,
        };
        (params, snap, root)
    }

    #[test]
    fn keeper_initial_checkpoint_no_progress_and_journal_roundtrip() {
        let tmp = unique_tmp("basic");
        let jpath = tmp.join("j").join("keeper.json");
        let (params, snap, root) = base_setup(false, 0, [0; 8], [1, 1, 1, 1, 1, 1, 1, 1]);
        let post_master = make_master(params.pool, params.mint, true, 1, [1; 8]);
        let ckpt0 = make_checkpoint(params.pool, params.master, 0, [1; 8], root);
        let rpc = MockRpc {
            genesis: "gen1".into(),
            snapshot: RefCell::new(snap),
            blockhash: BlockhashSnapshot {
                context_slot: 100,
                block_height: 50,
                last_valid_block_height: 200,
                blockhash: [0xaa; 32],
            },
            block_height: RefCell::new(50),
            bh_valid: true,
            sim_err: None,
            submit_calls: RefCell::new(vec![]),
            sign_override: None,
            confirmation: RefCell::new(ConfirmationState::Finalized {
                cu: Some(265_639),
                master: post_master.clone(),
                checkpoint: ckpt0,
            }),
        };
        let signer = Ed25519KeeperSigner(SigningKey::from_bytes(&[7u8; 32]));
        let mut journal = DurableJournal::open(jpath.clone(), params.pool, params.master, params.mint).unwrap();

        let out = run_once(&params, &rpc, &signer, &mut journal).unwrap();
        assert!(matches!(out, KeeperOutcome::Finalized { sequence: 0, cu: Some(265_639), .. }));
        assert_eq!(rpc.submit_calls.borrow().len(), 1);

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(fs::metadata(jpath.parent().unwrap()).unwrap().permissions().mode() & 0o777, 0o700);
            assert_eq!(fs::metadata(&jpath).unwrap().permissions().mode() & 0o777, 0o600);
        }

        // Reopen journal and run against unchanged post-state -> NoProgress, 0 new txs.
        let mut journal2 = DurableJournal::open(jpath.clone(), params.pool, params.master, params.mint).unwrap();
        assert_eq!(journal2.record_count(), 1);
        rpc.snapshot.borrow_mut().master = post_master;
        let out2 = run_once(&params, &rpc, &signer, &mut journal2).unwrap();
        assert!(matches!(out2, KeeperOutcome::NoProgress { next_sequence: 1, .. }));
        assert_eq!(rpc.submit_calls.borrow().len(), 1);

        // Tamper checksum -> fail closed.
        let mut raw = fs::read_to_string(&jpath).unwrap();
        raw = raw.replacen("ASJ24V1", "ASJ24V9", 1);
        fs::write(&jpath, raw).unwrap();
        assert!(matches!(
            DurableJournal::open(jpath, params.pool, params.master, params.mint),
            Err(KeeperError::InvalidJournal(_))
        ));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn keeper_rejects_bad_payer_genesis_regression_owner_executable_and_sim_fail() {
        let tmp = unique_tmp("neg");
        let (params, snap, root) = base_setup(true, 1, [2; 8], [2, 3, 2, 2, 2, 2, 2, 2]);
        let signer = Ed25519KeeperSigner(SigningKey::from_bytes(&[3u8; 32]));
        let rpc = MockRpc {
            genesis: "gen1".into(),
            snapshot: RefCell::new(snap.clone()),
            blockhash: BlockhashSnapshot {
                context_slot: 100,
                block_height: 50,
                last_valid_block_height: 200,
                blockhash: [0xbb; 32],
            },
            block_height: RefCell::new(50),
            bh_valid: true,
            sim_err: None,
            submit_calls: RefCell::new(vec![]),
            sign_override: None,
            confirmation: RefCell::new(ConfirmationState::Pending),
        };
        let mut j = DurableJournal::open(tmp.join("j.json"), params.pool, params.master, params.mint).unwrap();

        // Wrong payer.
        struct ZeroSigner;
        impl KeeperSigner for ZeroSigner {
            fn fee_payer(&self) -> Pubkey { Pubkey::default() }
            fn sign_message(&self, _m: &[u8]) -> Result<[u8; 64], KeeperError> { Ok([0; 64]) }
        }
        assert_eq!(run_once(&params, &rpc, &ZeroSigner, &mut j), Err(KeeperError::WrongPayer));

        // Genesis mismatch.
        let mut p_bad_gen = params.clone();
        p_bad_gen.expected_genesis = Some("wrong".into());
        assert_eq!(run_once(&p_bad_gen, &rpc, &signer, &mut j), Err(KeeperError::GenesisMismatch));

        // Lane regression.
        let mut reg_snap = snap.clone();
        reg_snap.lanes[0] = make_lane(params.pool, params.master, 0, 1);
        *rpc.snapshot.borrow_mut() = reg_snap;
        assert_eq!(run_once(&params, &rpc, &signer, &mut j), Err(KeeperError::LaneRegression));

        // Wrong owner on lane.
        let mut own_snap = snap.clone();
        own_snap.lanes[3].owner = Pubkey::new_from_array([0x99; 32]);
        *rpc.snapshot.borrow_mut() = own_snap;
        assert!(matches!(run_once(&params, &rpc, &signer, &mut j), Err(KeeperError::InvalidSnapshot(_))));

        // Executable master.
        let mut exe_snap = snap.clone();
        exe_snap.master.executable = true;
        *rpc.snapshot.borrow_mut() = exe_snap;
        assert!(matches!(run_once(&params, &rpc, &signer, &mut j), Err(KeeperError::InvalidSnapshot(_))));

        // Simulation failure submits nothing and writes no journal record.
        *rpc.snapshot.borrow_mut() = snap;
        let sim_rpc = MockRpc {
            sim_err: Some("sim boom".into()),
            genesis: "gen1".into(),
            snapshot: RefCell::new(rpc.snapshot.borrow().clone()),
            blockhash: rpc.blockhash,
            block_height: RefCell::new(50),
            bh_valid: true,
            submit_calls: RefCell::new(vec![]),
            sign_override: None,
            confirmation: RefCell::new(ConfirmationState::Pending),
        };
        assert!(matches!(run_once(&params, &sim_rpc, &signer, &mut j), Err(KeeperError::SimulationFailed(_))));
        assert_eq!(sim_rpc.submit_calls.borrow().len(), 0);
        assert_eq!(j.record_count(), 0);

        // Post-state mismatch (wrong bump byte) rejected.
        let post_m = make_master(params.pool, params.mint, true, 2, [2, 3, 2, 2, 2, 2, 2, 2]);
        let mut bad_ckpt = make_checkpoint(params.pool, params.master, 1, [2, 3, 2, 2, 2, 2, 2, 2], root);
        bad_ckpt.data[184] ^= 1;
        let dummy_rec = JournalRecord {
            sequence: 1,
            snapshot_slot: 100,
            lane_sequences: [2, 3, 2, 2, 2, 2, 2, 2],
            master_static_binding: master_static_binding(&decode_pool_v1_pair_forest_master_v1(&post_m.data).unwrap()),
            expected_global_root: encode_digest24_raw(&root),
            instruction_sha256: [0; 32],
            message_sha256: [0; 32],
            recent_blockhash: [0; 32],
            last_valid_block_height: 200,
            transaction_signature: [0; 64],
            signed_wire: vec![1; 70],
            stage: JournalStage::Submitted,
            created_at_ms: 0,
            finalized_cu: None,
            finalized_poststate_sha256: None,
        };
        assert!(matches!(
            validate_finalized_confirmation(params.pool, params.master, &dummy_rec, &post_m, &bad_ckpt),
            Err(KeeperError::FinalizedStateMismatch(_))
        ));

        // Corrupt global_root rejected when lane sequences match.
        let mut bad_root = root;
        bad_root[0] = M31(bad_root[0].0.wrapping_add(1) % aspis_core::field::P);
        let bad_root_ckpt = make_checkpoint(params.pool, params.master, 1, [2, 3, 2, 2, 2, 2, 2, 2], bad_root);
        assert!(matches!(
            validate_finalized_confirmation(params.pool, params.master, &dummy_rec, &post_m, &bad_root_ckpt),
            Err(KeeperError::FinalizedStateMismatch(_))
        ));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn keeper_handles_superseded_expired_and_signed_replay_without_resigning() {
        let tmp = unique_tmp("recovery");
        let jpath = tmp.join("keeper.json");
        let (params, snap, root) = base_setup(true, 1, [1; 8], [2, 1, 1, 1, 1, 1, 1, 1]);
        let signer = Ed25519KeeperSigner(SigningKey::from_bytes(&[5u8; 32]));
        let mut j = DurableJournal::open(jpath.clone(), params.pool, params.master, params.mint).unwrap();

        // Pre-populate a Signed-but-unsubmitted record.
        let orig_wire = vec![1u8; 80];
        let mut orig_sig = [0u8; 64];
        orig_sig.copy_from_slice(&orig_wire[1..65]);
        j.append_signed(JournalRecord {
            sequence: 1,
            snapshot_slot: 100,
            lane_sequences: [2, 1, 1, 1, 1, 1, 1, 1],
            master_static_binding: master_static_binding(&decode_pool_v1_pair_forest_master_v1(&snap.master.data).unwrap()),
            expected_global_root: encode_digest24_raw(&root),
            instruction_sha256: [1; 32],
            message_sha256: [2; 32],
            recent_blockhash: [0x11; 32],
            last_valid_block_height: 150,
            transaction_signature: orig_sig,
            signed_wire: orig_wire.clone(),
            stage: JournalStage::Signed,
            created_at_ms: 0,
            finalized_cu: None,
            finalized_poststate_sha256: None,
        })
        .unwrap();

        // 1. Sequence still 1 -> submits EXACT stored wire byte-for-byte, then reports Expired when height > lvh.
        let rpc = MockRpc {
            genesis: "gen1".into(),
            snapshot: RefCell::new(snap.clone()),
            blockhash: BlockhashSnapshot {
                context_slot: 100,
                block_height: 151,
                last_valid_block_height: 200,
                blockhash: [0x22; 32],
            },
            block_height: RefCell::new(151),
            bh_valid: false,
            sim_err: None,
            submit_calls: RefCell::new(vec![]),
            sign_override: None,
            confirmation: RefCell::new(ConfirmationState::Pending),
        };
        let out = run_once(&params, &rpc, &signer, &mut j).unwrap();
        assert_eq!(out, KeeperOutcome::Expired { sequence: 1 });
        assert_eq!(rpc.submit_calls.borrow()[0], orig_wire);

        // 2. Append a Signed record when chain has ALREADY moved to sequence 2 -> marked Superseded, 0 submits.
        j.append_signed(JournalRecord {
            sequence: 1,
            snapshot_slot: 100,
            lane_sequences: [2, 1, 1, 1, 1, 1, 1, 1],
            master_static_binding: master_static_binding(&decode_pool_v1_pair_forest_master_v1(&snap.master.data).unwrap()),
            expected_global_root: encode_digest24_raw(&root),
            instruction_sha256: [1; 32],
            message_sha256: [2; 32],
            recent_blockhash: [0x33; 32],
            last_valid_block_height: 250,
            transaction_signature: orig_sig,
            signed_wire: orig_wire,
            stage: JournalStage::Signed,
            created_at_ms: 0,
            finalized_cu: None,
            finalized_poststate_sha256: None,
        })
        .unwrap();
        let mut moved_snap = snap;
        moved_snap.master = make_master(params.pool, params.mint, true, 2, [2, 1, 1, 1, 1, 1, 1, 1]);
        *rpc.snapshot.borrow_mut() = moved_snap;
        rpc.submit_calls.borrow_mut().clear();
        let out2 = run_once(&params, &rpc, &signer, &mut j).unwrap();
        assert_eq!(out2, KeeperOutcome::Superseded { sequence: 1 });
        assert_eq!(rpc.submit_calls.borrow().len(), 0);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn keeper_rejects_excessive_priority_fee_and_cu_limit() {
        let pool = Pubkey::new_from_array([0x41; 32]);
        let mint = NATIVE_SOL_ASSET_MINT;
        assert!(KeeperParams::new(pool, mint, None, STRICT_CU_LIMIT + 1, 0, 1000).is_err());
        assert!(KeeperParams::new(pool, mint, None, 0, 0, 1000).is_err());
        assert!(KeeperParams::new(pool, mint, None, 1_000_000, 100_001, 1000).is_err());
        assert!(KeeperParams::new(pool, mint, None, 1_000_000, 50_000, 1000).is_ok());
    }
}
