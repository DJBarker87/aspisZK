//! Duplicate-nullifier ("Faerie Gold" Q6 A) defence for Aspis V2 width-24 received notes.
//!
//! Direct port of `crates/aspis-wallet/src/received.rs` to 40-byte canonical `Digest24`
//! commitments and nullifiers:
//! - Group received notes by canonical 40-byte nullifier.
//! - If the nullifier is recorded on chain (`ASNF24V1` B1 marker), the group contributes
//!   zero to any balance and no note in it is spendable.
//! - Otherwise, the group contributes the maximum value among its notes; that unique note
//!   (earliest on value tie) is `NoteStatus24::Unspent`, and every other note in the group
//!   is `NoteStatus24::Shadowed`.
//! - Shadowed notes are never counted in any balance, never offered to the payment builder,
//!   and never reported as received money.
//! - Receiving a note whose nullifier collides with an existing note or an already-spent
//!   nullifier emits a typed `DuplicateNullifierWarning24`.

use crate::note_format_v2::DIGEST24_BYTES;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteStatus24 {
    Unspent,
    Spent,
    Shadowed,
}

impl NoteStatus24 {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unspent => "unspent",
            Self::Spent => "spent",
            Self::Shadowed => "shadowed",
        }
    }

    pub const fn is_spendable(self) -> bool {
        matches!(self, Self::Unspent)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DuplicateNullifierReason24 {
    AlreadySpentOnChain,
    SharesNullifierWithKnownNote,
}

impl DuplicateNullifierReason24 {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AlreadySpentOnChain => "already_spent_on_chain",
            Self::SharesNullifierWithKnownNote => "shares_nullifier_with_known_note",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DuplicateNullifierWarning24 {
    pub commitment: [u8; DIGEST24_BYTES],
    pub nullifier: [u8; DIGEST24_BYTES],
    pub value: u32,
    pub asset_id: u32,
    pub reason: DuplicateNullifierReason24,
    pub shadowed: bool,
}

impl DuplicateNullifierWarning24 {
    pub const fn message(&self) -> &'static str {
        match self.reason {
            DuplicateNullifierReason24::AlreadySpentOnChain => {
                "Duplicate-nullifier note ignored: shares a nullifier with an already spent note and can never be spent."
            }
            DuplicateNullifierReason24::SharesNullifierWithKnownNote => {
                "Duplicate-nullifier note detected: shares a nullifier with another note; only the largest note in the group can ever be spent."
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiveOutcome24 {
    Accepted,
    DuplicateNullifier(DuplicateNullifierWarning24),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivedNoteEntry24<M = ()> {
    pub commitment: [u8; DIGEST24_BYTES],
    pub nullifier: [u8; DIGEST24_BYTES],
    pub value: u32,
    pub asset_id: u32,
    pub meta: M,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassifiedNote24<M = ()> {
    pub entry: ReceivedNoteEntry24<M>,
    pub status: NoteStatus24,
}

impl<M> ClassifiedNote24<M> {
    pub const fn spendable(&self) -> bool {
        self.status.is_spendable()
    }
}

#[derive(Clone, Debug)]
struct StoredEntry24<M> {
    entry: ReceivedNoteEntry24<M>,
    arrived_while_spent: bool,
}

#[derive(Clone, Debug)]
pub struct ReceivedNoteBook24<M = ()> {
    spent_nullifiers: BTreeSet<[u8; DIGEST24_BYTES]>,
    entries: Vec<StoredEntry24<M>>,
    groups: BTreeMap<[u8; DIGEST24_BYTES], Vec<usize>>,
    warnings: Vec<DuplicateNullifierWarning24>,
}

impl<M> ReceivedNoteBook24<M> {
    pub fn new(spent_nullifiers: BTreeSet<[u8; DIGEST24_BYTES]>) -> Self {
        Self {
            spent_nullifiers,
            entries: Vec::new(),
            groups: BTreeMap::new(),
            warnings: Vec::new(),
        }
    }

    pub fn from_history(
        entries: impl IntoIterator<Item = ReceivedNoteEntry24<M>>,
        spent_nullifiers: BTreeSet<[u8; DIGEST24_BYTES]>,
    ) -> Self {
        let mut book = Self::new(spent_nullifiers);
        for entry in entries {
            book.receive(entry);
        }
        book
    }

    pub fn receive(&mut self, entry: ReceivedNoteEntry24<M>) -> ReceiveOutcome24 {
        let nf = entry.nullifier;
        let idx = self.entries.len();
        let on_chain_spent = self.spent_nullifiers.contains(&nf);
        let group = self.groups.entry(nf).or_default();
        let existing_len = group.len();

        let warning = if on_chain_spent {
            if existing_len > 0 {
                // Earlier note(s) existed and nullifier is spent on chain; any colliding arrival is shadowed.
                Some(DuplicateNullifierWarning24 {
                    commitment: entry.commitment,
                    nullifier: nf,
                    value: entry.value,
                    asset_id: entry.asset_id,
                    reason: DuplicateNullifierReason24::AlreadySpentOnChain,
                    shadowed: true,
                })
            } else {
                // First seen note whose nullifier is already spent on chain is a normal spent note.
                None
            }
        } else if existing_len > 0 {
            let prev_max = group
                .iter()
                .map(|&i| self.entries[i].entry.value)
                .max()
                .unwrap_or(0);
            let shadowed = entry.value <= prev_max;
            Some(DuplicateNullifierWarning24 {
                commitment: entry.commitment,
                nullifier: nf,
                value: entry.value,
                asset_id: entry.asset_id,
                reason: DuplicateNullifierReason24::SharesNullifierWithKnownNote,
                shadowed,
            })
        } else {
            None
        };

        let arrived_while_spent = on_chain_spent && existing_len > 0;
        self.entries.push(StoredEntry24 {
            entry,
            arrived_while_spent,
        });
        group.push(idx);

        if let Some(w) = warning {
            self.warnings.push(w.clone());
            ReceiveOutcome24::DuplicateNullifier(w)
        } else {
            ReceiveOutcome24::Accepted
        }
    }

    pub fn warnings(&self) -> &[DuplicateNullifierWarning24] {
        &self.warnings
    }

    fn winner_index(&self, indices: &[usize]) -> Option<usize> {
        let mut best: Option<(usize, u32)> = None;
        for &i in indices {
            let v = self.entries[i].entry.value;
            if best.map(|(_, bv)| v > bv).unwrap_or(true) {
                best = Some((i, v));
            }
        }
        best.map(|(i, _)| i)
    }

    pub fn totals(&self) -> Result<BTreeMap<u32, u64>, &'static str> {
        let mut out: BTreeMap<u32, u64> = BTreeMap::new();
        for (nf, indices) in &self.groups {
            if self.spent_nullifiers.contains(nf) {
                continue;
            }
            if let Some(win) = self.winner_index(indices) {
                let e = &self.entries[win].entry;
                if e.value == 0 {
                    continue;
                }
                let slot = out.entry(e.asset_id).or_insert(0);
                *slot = slot.checked_add(u64::from(e.value)).ok_or("balance overflow")?;
            }
        }
        Ok(out)
    }

    pub fn into_classified_notes(self) -> Vec<ClassifiedNote24<M>> {
        let mut statuses = vec![NoteStatus24::Shadowed; self.entries.len()];
        for (nf, indices) in &self.groups {
            if self.spent_nullifiers.contains(nf) {
                if let Some(&first) = indices.first() {
                    statuses[first] = NoteStatus24::Spent;
                }
                for &i in indices.iter().skip(1) {
                    statuses[i] = if self.entries[i].arrived_while_spent {
                        NoteStatus24::Shadowed
                    } else {
                        NoteStatus24::Spent
                    };
                }
            } else if let Some(win) = self.winner_index(indices) {
                statuses[win] = NoteStatus24::Unspent;
            }
        }
        self.entries
            .into_iter()
            .zip(statuses)
            .map(|(stored, status)| ClassifiedNote24 {
                entry: stored.entry,
                status,
            })
            .collect()
    }
}
