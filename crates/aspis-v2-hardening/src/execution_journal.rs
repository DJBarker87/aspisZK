//! H3: Append-only hash-chained execution journal and finality join for Aspis V2.
//!
//! Modelled on V1 `relayer_execution_journal.rs` and `relayer_finality_join.rs`.
//! Enforces that a landed `FinalizedFailure` can never be reclassified as
//! `ExpiredBeforeLand`, and binds finalized signature-status hints to agreed
//! two-provider block/ingest receipts.

use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;

pub const JOURNAL_MAGIC_V2: &str = "ASJEX24V1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExecutionPhaseV2 {
    Simulated,
    Signed,
    Submitted,
    FinalizedSuccess,
    FinalizedFailure,
    ExpiredBeforeLand,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct JournalEntryV2 {
    pub magic: String,
    pub seq: u64,
    pub prev_sha256: [u8; 32],
    pub nullifier_hex: String,
    pub signature: Option<String>,
    pub phase: ExecutionPhaseV2,
    pub evidence_sha256: [u8; 32],
    pub entry_sha256: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JournalErrorV2 {
    InvalidTransition,
    ChainBreak,
    TamperedEntry,
    InvalidMagic,
    Io(String),
    Json(String),
}

fn compute_entry_hash(entry: &JournalEntryV2) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"aspis:v2:execution-journal:entry:sha256:v1");
    h.update(entry.seq.to_le_bytes());
    h.update(entry.prev_sha256);
    h.update(entry.nullifier_hex.as_bytes());
    match &entry.signature {
        Some(s) => {
            h.update([1u8]);
            h.update(s.as_bytes());
        }
        None => h.update([0u8]),
    }
    h.update([match entry.phase {
        ExecutionPhaseV2::Simulated => 1,
        ExecutionPhaseV2::Signed => 2,
        ExecutionPhaseV2::Submitted => 3,
        ExecutionPhaseV2::FinalizedSuccess => 4,
        ExecutionPhaseV2::FinalizedFailure => 5,
        ExecutionPhaseV2::ExpiredBeforeLand => 6,
    }]);
    h.update(entry.evidence_sha256);
    h.finalize().into()
}

fn transition_allowed(prev: Option<ExecutionPhaseV2>, next: ExecutionPhaseV2) -> bool {
    match (prev, next) {
        (None, ExecutionPhaseV2::Simulated) => true,
        (Some(ExecutionPhaseV2::Simulated), ExecutionPhaseV2::Signed) => true,
        (Some(ExecutionPhaseV2::Signed), ExecutionPhaseV2::Submitted) => true,
        (Some(ExecutionPhaseV2::Submitted), ExecutionPhaseV2::FinalizedSuccess) => true,
        (Some(ExecutionPhaseV2::Submitted), ExecutionPhaseV2::FinalizedFailure) => true,
        (Some(ExecutionPhaseV2::Submitted), ExecutionPhaseV2::ExpiredBeforeLand) => true,
        // Finalized states are terminal: FinalizedFailure never becomes ExpiredBeforeLand.
        _ => false,
    }
}

#[derive(Debug)]
pub struct ExecutionJournalV2 {
    seq: u64,
    tip_sha256: [u8; 32],
    state_by_nf: BTreeMap<String, ExecutionPhaseV2>,
    entries: Vec<JournalEntryV2>,
}

impl ExecutionJournalV2 {
    pub fn empty() -> Self {
        Self {
            seq: 0,
            tip_sha256: [0u8; 32],
            state_by_nf: BTreeMap::new(),
            entries: Vec::new(),
        }
    }

    pub fn append(
        &mut self,
        nullifier_hex: String,
        signature: Option<String>,
        phase: ExecutionPhaseV2,
        evidence_sha256: [u8; 32],
    ) -> Result<JournalEntryV2, JournalErrorV2> {
        let prev = self.state_by_nf.get(&nullifier_hex).copied();
        if !transition_allowed(prev, phase) {
            return Err(JournalErrorV2::InvalidTransition);
        }
        let mut entry = JournalEntryV2 {
            magic: JOURNAL_MAGIC_V2.to_owned(),
            seq: self.seq,
            prev_sha256: self.tip_sha256,
            nullifier_hex: nullifier_hex.clone(),
            signature,
            phase,
            evidence_sha256,
            entry_sha256: [0u8; 32],
        };
        entry.entry_sha256 = compute_entry_hash(&entry);
        self.seq += 1;
        self.tip_sha256 = entry.entry_sha256;
        self.state_by_nf.insert(nullifier_hex, phase);
        self.entries.push(entry.clone());
        Ok(entry)
    }

    pub fn state_of(&self, nullifier_hex: &str) -> Option<ExecutionPhaseV2> {
        self.state_by_nf.get(nullifier_hex).copied()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn save_jsonl(&self, path: &Path) -> Result<(), JournalErrorV2> {
        let tmp = path.with_extension("tmp");
        let mut f = OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .open(&tmp)
            .map_err(|e| JournalErrorV2::Io(e.to_string()))?;
        for e in &self.entries {
            let line = serde_json::to_string(e).map_err(|er| JournalErrorV2::Json(er.to_string()))?;
            writeln!(f, "{line}").map_err(|er| JournalErrorV2::Io(er.to_string()))?;
        }
        f.sync_all().map_err(|e| JournalErrorV2::Io(e.to_string()))?;
        fs::rename(&tmp, path).map_err(|e| JournalErrorV2::Io(e.to_string()))
    }

    pub fn load_and_verify_jsonl(path: &Path) -> Result<Self, JournalErrorV2> {
        let f = File::open(path).map_err(|e| JournalErrorV2::Io(e.to_string()))?;
        let mut journal = Self::empty();
        for line_res in BufReader::new(f).lines() {
            let line = line_res.map_err(|e| JournalErrorV2::Io(e.to_string()))?;
            if line.trim().is_empty() {
                continue;
            }
            let entry: JournalEntryV2 =
                serde_json::from_str(&line).map_err(|e| JournalErrorV2::Json(e.to_string()))?;
            if entry.magic != JOURNAL_MAGIC_V2 {
                return Err(JournalErrorV2::InvalidMagic);
            }
            if entry.seq != journal.seq || entry.prev_sha256 != journal.tip_sha256 {
                return Err(JournalErrorV2::ChainBreak);
            }
            if compute_entry_hash(&entry) != entry.entry_sha256 {
                return Err(JournalErrorV2::TamperedEntry);
            }
            let prev = journal.state_by_nf.get(&entry.nullifier_hex).copied();
            if !transition_allowed(prev, entry.phase) {
                return Err(JournalErrorV2::InvalidTransition);
            }
            journal.seq += 1;
            journal.tip_sha256 = entry.entry_sha256;
            journal
                .state_by_nf
                .insert(entry.nullifier_hex.clone(), entry.phase);
            journal.entries.push(entry);
        }
        Ok(journal)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalizedStatusHintV2 {
    pub startup_receipt_digest: [u8; 32],
    pub provider_set_digest: [u8; 32],
    pub status_context_slot: u64,
    pub landed_slot: u64,
    pub signature: String,
    pub succeeded: bool,
    pub execution_result_sha256: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgreedBlockIngestV2 {
    pub startup_receipt_digest: [u8; 32],
    pub provider_set_digest: [u8; 32],
    pub block_request_binding_sha256: [u8; 32],
    pub landed_slot: u64,
    pub signature: String,
    pub nullifier_hex: String,
    pub succeeded: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedFinalityObservationV2 {
    pub landed_slot: u64,
    pub signature: String,
    pub nullifier_hex: String,
    pub succeeded: bool,
    pub evidence_sha256: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FinalityJoinErrorV2 {
    StartupReceiptMismatch,
    ProviderSetMismatch,
    StatusContextBeforeLanded,
    LandedSlotMismatch,
    SignatureMismatch,
    OutcomeMismatch,
}

pub fn join_relayer_finality_v2(
    startup_receipt_digest: &[u8; 32],
    provider_set_digest: &[u8; 32],
    hint: &FinalizedStatusHintV2,
    ingest: &AgreedBlockIngestV2,
) -> Result<SealedFinalityObservationV2, FinalityJoinErrorV2> {
    if &hint.startup_receipt_digest != startup_receipt_digest
        || &ingest.startup_receipt_digest != startup_receipt_digest
    {
        return Err(FinalityJoinErrorV2::StartupReceiptMismatch);
    }
    if &hint.provider_set_digest != provider_set_digest
        || &ingest.provider_set_digest != provider_set_digest
    {
        return Err(FinalityJoinErrorV2::ProviderSetMismatch);
    }
    if hint.status_context_slot < hint.landed_slot {
        return Err(FinalityJoinErrorV2::StatusContextBeforeLanded);
    }
    if hint.landed_slot != ingest.landed_slot {
        return Err(FinalityJoinErrorV2::LandedSlotMismatch);
    }
    if hint.signature != ingest.signature {
        return Err(FinalityJoinErrorV2::SignatureMismatch);
    }
    if hint.succeeded != ingest.succeeded {
        return Err(FinalityJoinErrorV2::OutcomeMismatch);
    }
    let mut h = Sha256::new();
    h.update(b"aspis:v2:finality-join:sha256:v1");
    h.update(startup_receipt_digest);
    h.update(provider_set_digest);
    h.update(ingest.block_request_binding_sha256);
    h.update(hint.execution_result_sha256);
    h.update(hint.landed_slot.to_le_bytes());
    h.update(hint.signature.as_bytes());
    h.update([u8::from(hint.succeeded)]);
    Ok(SealedFinalityObservationV2 {
        landed_slot: hint.landed_slot,
        signature: hint.signature.clone(),
        nullifier_hex: ingest.nullifier_hex.clone(),
        succeeded: hint.succeeded,
        evidence_sha256: h.finalize().into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn journal_enforces_state_machine_and_detects_tampering() {
        let mut j = ExecutionJournalV2::empty();
        let nf = "11".repeat(40);
        j.append(nf.clone(), None, ExecutionPhaseV2::Simulated, [1; 32])
            .unwrap();
        j.append(
            nf.clone(),
            Some("sig1".into()),
            ExecutionPhaseV2::Signed,
            [2; 32],
        )
        .unwrap();
        j.append(
            nf.clone(),
            Some("sig1".into()),
            ExecutionPhaseV2::Submitted,
            [3; 32],
        )
        .unwrap();
        let obs = join_relayer_finality_v2(
            &[9; 32],
            &[8; 32],
            &FinalizedStatusHintV2 {
                startup_receipt_digest: [9; 32],
                provider_set_digest: [8; 32],
                status_context_slot: 50,
                landed_slot: 48,
                signature: "sig1".into(),
                succeeded: false,
                execution_result_sha256: [7; 32],
            },
            &AgreedBlockIngestV2 {
                startup_receipt_digest: [9; 32],
                provider_set_digest: [8; 32],
                block_request_binding_sha256: [6; 32],
                landed_slot: 48,
                signature: "sig1".into(),
                nullifier_hex: nf.clone(),
                succeeded: false,
            },
        )
        .unwrap();
        j.append(
            nf.clone(),
            Some(obs.signature),
            ExecutionPhaseV2::FinalizedFailure,
            obs.evidence_sha256,
        )
        .unwrap();
        // FinalizedFailure MUST NOT transition to ExpiredBeforeLand.
        assert_eq!(
            j.append(
                nf.clone(),
                Some("sig1".into()),
                ExecutionPhaseV2::ExpiredBeforeLand,
                [4; 32]
            )
            .unwrap_err(),
            JournalErrorV2::InvalidTransition
        );

        let path = std::env::temp_dir().join(format!("aspis-v2-h3-{}.jsonl", std::process::id()));
        j.save_jsonl(&path).unwrap();
        let reloaded = ExecutionJournalV2::load_and_verify_jsonl(&path).unwrap();
        assert_eq!(reloaded.len(), 4);
        assert_eq!(reloaded.state_of(&nf), Some(ExecutionPhaseV2::FinalizedFailure));

        // Flip one byte in file -> tampered entry detected.
        let mut raw = fs::read_to_string(&path).unwrap();
        raw = raw.replacen("sig1", "sig2", 1);
        fs::write(&path, raw).unwrap();
        assert_eq!(
            ExecutionJournalV2::load_and_verify_jsonl(&path).unwrap_err(),
            JournalErrorV2::TamperedEntry
        );
        let _ = fs::remove_file(&path);
    }

    #[test]
    fn finality_join_rejects_mismatched_outcomes_and_slots() {
        let h = FinalizedStatusHintV2 {
            startup_receipt_digest: [9; 32],
            provider_set_digest: [8; 32],
            status_context_slot: 50,
            landed_slot: 50,
            signature: "s".into(),
            succeeded: true,
            execution_result_sha256: [1; 32],
        };
        let mut ing = AgreedBlockIngestV2 {
            startup_receipt_digest: [9; 32],
            provider_set_digest: [8; 32],
            block_request_binding_sha256: [2; 32],
            landed_slot: 50,
            signature: "s".into(),
            nullifier_hex: "00".repeat(40),
            succeeded: false,
        };
        assert_eq!(
            join_relayer_finality_v2(&[9; 32], &[8; 32], &h, &ing).unwrap_err(),
            FinalityJoinErrorV2::OutcomeMismatch
        );
        ing.succeeded = true;
        ing.landed_slot = 49;
        assert_eq!(
            join_relayer_finality_v2(&[9; 32], &[8; 32], &h, &ing).unwrap_err(),
            FinalityJoinErrorV2::LandedSlotMismatch
        );
    }
}
