//! Duplicate-nullifier ("Faerie Gold") defence for received notes.
//!
//! A note's nullifier is `Poseidon2(nullifier_key, salt)`. Because a sender
//! chooses the output salt, two notes to the same owner with the same salt
//! share one nullifier even if their values and commitments differ. Both can
//! land in the Pool tree, but at most one can ever be spent on chain.
//!
//! This module implements the single wallet-side grouping rule:
//! - Group received notes by canonical 32-byte nullifier.
//! - If the nullifier is already recorded on chain, the group contributes zero
//!   to any balance and no note in it is spendable.
//! - Otherwise, the group contributes the maximum value among its notes; that
//!   unique note (earliest on value tie) is `NoteStatus::Unspent`, and every
//!   other note in the group is `NoteStatus::Shadowed`.
//! - Shadowed notes are never counted in any balance, never offered to the
//!   payment builder, and never reported as received money.
//! - Receiving a note whose nullifier matches a known note (spent, unspent, or
//!   shadowed) or an on-chain spent nullifier raises a typed
//!   `DuplicateNullifierWarning`.

use crate::{envelope::NoteOpeningV1, Error};
use aspis_statement::{decode_digest_canonical, encode_digest_canonical, pool_v1::pool_v1_nullifier};
use std::collections::{BTreeMap, BTreeSet};

/// Classification of a received note under the duplicate-nullifier rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteStatus {
    /// Unique spendable representative of an unspent nullifier group (maximum value).
    Unspent,
    /// Note whose nullifier is recorded on chain.
    Spent,
    /// Shares a nullifier with another note (or an already-spent nullifier) and can never be spent.
    Shadowed,
}

impl NoteStatus {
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

/// Reason a duplicate-nullifier warning was raised on receive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DuplicateNullifierReason {
    /// The note's nullifier is already recorded on chain.
    AlreadySpentOnChain,
    /// Another known note in the wallet already has this nullifier.
    SharesNullifierWithKnownNote,
}

impl DuplicateNullifierReason {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AlreadySpentOnChain => "already_spent_on_chain",
            Self::SharesNullifierWithKnownNote => "shares_nullifier_with_known_note",
        }
    }
}

/// Typed warning raised when a received note collides with an existing or spent nullifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DuplicateNullifierWarning {
    pub commitment: [u8; 32],
    pub nullifier: [u8; 32],
    pub value: u32,
    pub asset_id: u32,
    pub reason: DuplicateNullifierReason,
    /// True if this incoming note is shadowed; false if it superseded a smaller unspent note
    /// (in which case the earlier note became shadowed).
    pub shadowed: bool,
}

impl DuplicateNullifierWarning {
    /// Plain human-readable warning text suitable for UI display.
    pub const fn message(&self) -> &'static str {
        match self.reason {
            DuplicateNullifierReason::AlreadySpentOnChain => {
                "Duplicate-nullifier note ignored: shares a nullifier with an already spent note and can never be spent."
            }
            DuplicateNullifierReason::SharesNullifierWithKnownNote => {
                "Duplicate-nullifier note detected: shares a nullifier with another note; only the largest note in the group can ever be spent."
            }
        }
    }
}

/// Outcome of receiving one note into a [`ReceivedNoteBook`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiveOutcome {
    /// New note with a fresh, unspent nullifier.
    Accepted,
    /// New note whose nullifier collides with a known note or an already-spent nullifier.
    DuplicateNullifier(DuplicateNullifierWarning),
}

impl ReceiveOutcome {
    pub fn warning(&self) -> Option<&DuplicateNullifierWarning> {
        match self {
            Self::Accepted => None,
            Self::DuplicateNullifier(w) => Some(w),
        }
    }
}

/// A received note with its canonical commitment, canonical nullifier, value, asset, and caller metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivedNoteEntry<M = ()> {
    pub commitment: [u8; 32],
    pub nullifier: [u8; 32],
    pub value: u32,
    pub asset_id: u32,
    pub meta: M,
}

/// A received note together with its computed [`NoteStatus`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassifiedNote<M = ()> {
    pub entry: ReceivedNoteEntry<M>,
    pub status: NoteStatus,
}

impl<M> ClassifiedNote<M> {
    pub const fn spendable(&self) -> bool {
        self.status.is_spendable()
    }
}

#[derive(Clone, Debug)]
struct StoredEntry<M> {
    entry: ReceivedNoteEntry<M>,
    /// True if this note arrived when its nullifier was already known spent on chain.
    arrived_while_spent: bool,
}

/// Stateful note book implementing the exact duplicate-nullifier grouping rule.
#[derive(Clone, Debug)]
pub struct ReceivedNoteBook<M = ()> {
    spent_nullifiers: BTreeSet<[u8; 32]>,
    entries: Vec<StoredEntry<M>>,
    groups: BTreeMap<[u8; 32], Vec<usize>>,
    warnings: Vec<DuplicateNullifierWarning>,
}

impl<M> Default for ReceivedNoteBook<M> {
    fn default() -> Self {
        Self::new(BTreeSet::new())
    }
}

impl<M> ReceivedNoteBook<M> {
    /// Create an empty note book initialized with the set of nullifiers already recorded on chain.
    pub fn new(spent_nullifiers: BTreeSet<[u8; 32]>) -> Self {
        Self {
            spent_nullifiers,
            entries: Vec::new(),
            groups: BTreeMap::new(),
            warnings: Vec::new(),
        }
    }

    /// Build a note book from a complete chronological history of received notes and the current
    /// set of on-chain spent nullifier markers.
    ///
    /// A single note whose nullifier is in `spent_nullifiers` is a normal spent note and does not
    /// raise a duplicate-nullifier warning; a second (or later) note sharing a nullifier with any
    /// earlier note always raises a warning (with `AlreadySpentOnChain` if the nullifier is spent,
    /// or `SharesNullifierWithKnownNote` if unspent).
    pub fn from_history<I>(entries: I, spent_nullifiers: BTreeSet<[u8; 32]>) -> Self
    where
        I: IntoIterator<Item = ReceivedNoteEntry<M>>,
    {
        let mut book = Self::new(BTreeSet::new());
        for entry in entries {
            let _ = book.receive(entry);
        }
        for nf in spent_nullifiers {
            book.mark_nullifier_spent(nf);
        }
        // Refresh warning reason/shadowed flags against the final spent set.
        for warning in &mut book.warnings {
            if book.spent_nullifiers.contains(&warning.nullifier) {
                warning.reason = DuplicateNullifierReason::AlreadySpentOnChain;
                warning.shadowed = true;
            }
        }
        book
    }

    /// Record that a nullifier now has an on-chain marker account.
    pub fn mark_nullifier_spent(&mut self, nullifier: [u8; 32]) {
        self.spent_nullifiers.insert(nullifier);
    }

    /// Receive a new note occurrence (in chronological scan order).
    ///
    /// Raises [`ReceiveOutcome::DuplicateNullifier`] whenever `entry.nullifier` already belongs to
    /// a known note in this book (spent, unspent, or shadowed) OR is already recorded on chain.
    pub fn receive(&mut self, entry: ReceivedNoteEntry<M>) -> ReceiveOutcome {
        let nf = entry.nullifier;
        let is_spent_on_chain = self.spent_nullifiers.contains(&nf);
        let existing_group = self.groups.get(&nf);
        let already_known = existing_group.map_or(false, |g| !g.is_empty());

        let idx = self.entries.len();
        let commitment = entry.commitment;
        let value = entry.value;
        let asset_id = entry.asset_id;
        self.entries.push(StoredEntry {
            entry,
            arrived_while_spent: is_spent_on_chain,
        });
        self.groups.entry(nf).or_default().push(idx);

        if is_spent_on_chain || already_known {
            let reason = if is_spent_on_chain {
                DuplicateNullifierReason::AlreadySpentOnChain
            } else {
                DuplicateNullifierReason::SharesNullifierWithKnownNote
            };
            let winner = self.group_winner(&nf);
            let shadowed = winner != Some(idx);
            let warning = DuplicateNullifierWarning {
                commitment,
                nullifier: nf,
                value,
                asset_id,
                reason,
                shadowed,
            };
            self.warnings.push(warning.clone());
            ReceiveOutcome::DuplicateNullifier(warning)
        } else {
            ReceiveOutcome::Accepted
        }
    }

    /// Warnings recorded so far.
    pub fn warnings(&self) -> &[DuplicateNullifierWarning] {
        &self.warnings
    }

    /// For an unspent nullifier group, return the entry index with the maximum value
    /// (breaking ties deterministically in favor of the earliest received note).
    /// Returns `None` if the nullifier is recorded on chain.
    fn group_winner(&self, nullifier: &[u8; 32]) -> Option<usize> {
        if self.spent_nullifiers.contains(nullifier) {
            return None;
        }
        let indices = self.groups.get(nullifier)?;
        let mut best: Option<(usize, u32)> = None;
        for &idx in indices {
            let val = self.entries[idx].entry.value;
            match best {
                None => best = Some((idx, val)),
                Some((_, best_val)) if val > best_val => best = Some((idx, val)),
                Some(_) => {}
            }
        }
        best.map(|(idx, _)| idx)
    }

    fn compute_statuses(&self) -> Vec<NoteStatus> {
        let mut statuses = vec![NoteStatus::Shadowed; self.entries.len()];
        for (nf, indices) in &self.groups {
            if self.spent_nullifiers.contains(nf) {
                // If the earliest note in the group arrived before the nullifier was spent,
                // mark it Spent and every subsequent duplicate Shadowed. If even the first
                // note arrived after the nullifier was already recorded on chain, every note
                // in the group is Shadowed.
                if let Some(&first_idx) = indices.first() {
                    if !self.entries[first_idx].arrived_while_spent {
                        statuses[first_idx] = NoteStatus::Spent;
                    }
                }
            } else if let Some(winner_idx) = self.group_winner(nf) {
                statuses[winner_idx] = NoteStatus::Unspent;
            }
        }
        statuses
    }

    /// Classify every note in chronological insertion order.
    pub fn classified_notes(&self) -> Vec<ClassifiedNote<&M>> {
        let statuses = self.compute_statuses();
        self.entries
            .iter()
            .zip(statuses)
            .map(|(stored, status)| ClassifiedNote {
                entry: ReceivedNoteEntry {
                    commitment: stored.entry.commitment,
                    nullifier: stored.entry.nullifier,
                    value: stored.entry.value,
                    asset_id: stored.entry.asset_id,
                    meta: &stored.entry.meta,
                },
                status,
            })
            .collect()
    }

    /// Consume the book and return every note with its computed status in chronological order.
    pub fn into_classified_notes(self) -> Vec<ClassifiedNote<M>> {
        let statuses = self.compute_statuses();
        self.entries
            .into_iter()
            .zip(statuses)
            .map(|(stored, status)| ClassifiedNote {
                entry: stored.entry,
                status,
            })
            .collect()
    }

    /// Sum spendable balances per asset id: counts ONLY the maximum-value note of each unspent
    /// nullifier group (zero for spent groups and zero for shadowed notes).
    pub fn totals(&self) -> Result<BTreeMap<u32, u64>, Error> {
        let statuses = self.compute_statuses();
        let mut totals = BTreeMap::<u32, u64>::new();
        for (stored, status) in self.entries.iter().zip(statuses) {
            let entry = totals.entry(stored.entry.asset_id).or_default();
            if status.is_spendable() {
                *entry = entry
                    .checked_add(u64::from(stored.entry.value))
                    .ok_or(Error::InvalidValue)?;
            }
        }
        Ok(totals)
    }

    /// Return all spendable notes (the unique maximum-value representative of each unspent
    /// nullifier group with positive value), sorted descending by value.
    pub fn spendable_notes(&self) -> Vec<&ReceivedNoteEntry<M>> {
        let statuses = self.compute_statuses();
        let mut out: Vec<(usize, &ReceivedNoteEntry<M>)> = self
            .entries
            .iter()
            .enumerate()
            .zip(statuses)
            .filter_map(|((idx, stored), status)| {
                if status.is_spendable() && stored.entry.value > 0 {
                    Some((idx, &stored.entry))
                } else {
                    None
                }
            })
            .collect();
        out.sort_by(|(ia, a), (ib, b)| b.value.cmp(&a.value).then_with(|| ia.cmp(ib)));
        out.into_iter().map(|(_, e)| e).collect()
    }

    /// Pick the largest spendable note (optionally filtered by `asset_id`).
    /// Never returns a spent or shadowed note.
    pub fn pick_spendable(&self, asset_id: Option<u32>) -> Option<&ReceivedNoteEntry<M>> {
        self.spendable_notes()
            .into_iter()
            .find(|e| asset_id.map_or(true, |a| e.asset_id == a))
    }
}

/// Derive the canonical 32-byte nullifier `Poseidon2(nullifier_key, salt)` for a note opening.
pub fn note_nullifier_bytes(
    nullifier_key_bytes: &[u8; 32],
    opening: &NoteOpeningV1,
) -> Result<[u8; 32], Error> {
    let key = decode_digest_canonical(nullifier_key_bytes).map_err(|_| Error::InvalidBinding)?;
    let salt = decode_digest_canonical(opening.salt()).map_err(|_| Error::InvalidBinding)?;
    Ok(encode_digest_canonical(&pool_v1_nullifier(&key, &salt)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::pool_v1_note_commitment;

    fn digest_bytes(seed: u32) -> [u8; 32] {
        let d = [
            M31(seed + 1),
            M31(seed + 2),
            M31(seed + 3),
            M31(seed + 4),
            M31(seed + 5),
            M31(seed + 6),
            M31(seed + 7),
            M31(seed + 8),
        ];
        encode_digest_canonical(&d)
    }

    fn mk_entry(key_seed: u32, salt_seed: u32, value: u32, label: &'static str) -> ReceivedNoteEntry<&'static str> {
        let key_bytes = digest_bytes(key_seed);
        let key = decode_digest_canonical(&key_bytes).unwrap();
        let owner = aspis_statement::derive_owner_key(&key);
        let salt_bytes = digest_bytes(salt_seed);
        let salt = decode_digest_canonical(&salt_bytes).unwrap();
        let cm = encode_digest_canonical(&pool_v1_note_commitment(&owner, value, M31(77), &salt));
        let opening = NoteOpeningV1::new(encode_digest_canonical(&owner), value, 77, salt_bytes).unwrap();
        let nf = note_nullifier_bytes(&key_bytes, &opening).unwrap();
        ReceivedNoteEntry {
            commitment: cm,
            nullifier: nf,
            value,
            asset_id: 77,
            meta: label,
        }
    }

    // Test (1): one note spent first, then a second note with the same owner and salt and a larger value:
    // balance counts zero for the group, the second note is shadowed, warning raised, never offered to builder.
    #[test]
    fn dupnf_case1_spent_first_then_larger_duplicate() {
        let n1 = mk_entry(10, 100, 100, "first-spent");
        let n2 = mk_entry(10, 100, 500, "second-larger");
        assert_eq!(n1.nullifier, n2.nullifier);
        assert_ne!(n1.commitment, n2.commitment);

        // Incremental receive flow
        let mut book = ReceivedNoteBook::default();
        assert_eq!(book.receive(n1.clone()), ReceiveOutcome::Accepted);
        book.mark_nullifier_spent(n1.nullifier);
        let outcome = book.receive(n2.clone());
        let warn = outcome.warning().expect("warning must be raised on receive");
        assert_eq!(warn.reason, DuplicateNullifierReason::AlreadySpentOnChain);
        assert!(warn.shadowed);
        assert_eq!(book.totals().unwrap().get(&77).copied().unwrap_or(0), 0);
        assert!(book.pick_spendable(Some(77)).is_none());
        let classified = book.classified_notes();
        assert_eq!(classified[0].status, NoteStatus::Spent);
        assert_eq!(classified[1].status, NoteStatus::Shadowed);
        assert!(!classified[1].spendable());

        // Full-history replay flow (as in flow_balance)
        let mut spent = BTreeSet::new();
        spent.insert(n1.nullifier);
        let hist = ReceivedNoteBook::from_history([n1, n2], spent);
        assert_eq!(hist.totals().unwrap().get(&77).copied().unwrap_or(0), 0);
        assert_eq!(hist.warnings().len(), 1);
        assert_eq!(hist.warnings()[0].reason, DuplicateNullifierReason::AlreadySpentOnChain);
        assert!(hist.warnings()[0].shadowed);
        assert!(hist.pick_spendable(Some(77)).is_none());
        let hc = hist.classified_notes();
        assert_eq!(hc[0].status, NoteStatus::Spent);
        assert_eq!(hc[1].status, NoteStatus::Shadowed);
    }

    // Test (2): two unspent notes with the same owner and salt and different values:
    // balance counts only the larger, smaller is shadowed, builder picks the larger, warning raised.
    #[test]
    fn dupnf_case2_two_unspent_different_values() {
        let large = mk_entry(20, 200, 700, "large");
        let small = mk_entry(20, 200, 250, "small");
        assert_eq!(large.nullifier, small.nullifier);

        let mut book = ReceivedNoteBook::default();
        assert_eq!(book.receive(large.clone()), ReceiveOutcome::Accepted);
        let warn = book.receive(small.clone()).warning().expect("warning on duplicate").clone();
        assert_eq!(warn.reason, DuplicateNullifierReason::SharesNullifierWithKnownNote);
        assert!(warn.shadowed);

        assert_eq!(book.totals().unwrap().get(&77).copied(), Some(700));
        let picked = book.pick_spendable(Some(77)).expect("largest note spendable");
        assert_eq!(picked.meta, "large");
        assert_eq!(picked.value, 700);
        assert_eq!(book.spendable_notes().len(), 1);

        let c = book.classified_notes();
        assert_eq!(c[0].status, NoteStatus::Unspent);
        assert_eq!(c[1].status, NoteStatus::Shadowed);
    }

    // Test (3): two notes with the same nullifier and the SAME value:
    // counted once, second is shadowed, warning raised.
    #[test]
    fn dupnf_case3_same_nullifier_same_value_counted_once() {
        let a = mk_entry(30, 300, 400, "first-400");
        let b = mk_entry(30, 300, 400, "second-400");
        assert_eq!(a.nullifier, b.nullifier);
        assert_eq!(a.commitment, b.commitment);

        let mut book = ReceivedNoteBook::default();
        assert_eq!(book.receive(a), ReceiveOutcome::Accepted);
        let warn = book.receive(b).warning().expect("warning on equal-value duplicate").clone();
        assert_eq!(warn.reason, DuplicateNullifierReason::SharesNullifierWithKnownNote);
        assert!(warn.shadowed);

        assert_eq!(book.totals().unwrap().get(&77).copied(), Some(400));
        assert_eq!(book.spendable_notes().len(), 1);
        assert_eq!(book.pick_spendable(Some(77)).unwrap().meta, "first-400");

        let c = book.classified_notes();
        assert_eq!(c[0].status, NoteStatus::Unspent);
        assert_eq!(c[1].status, NoteStatus::Shadowed);
    }

    // Test (4): a shadowed note is never offered to the payment builder
    // (also when it arrives first and the larger one second).
    #[test]
    fn dupnf_case4_smaller_first_larger_second_never_offers_shadowed() {
        let small = mk_entry(40, 400, 150, "small-first");
        let large = mk_entry(40, 400, 900, "large-second");
        assert_eq!(small.nullifier, large.nullifier);

        let mut book = ReceivedNoteBook::default();
        assert_eq!(book.receive(small), ReceiveOutcome::Accepted);
        let warn = book.receive(large).warning().expect("warning when larger arrives second").clone();
        assert_eq!(warn.reason, DuplicateNullifierReason::SharesNullifierWithKnownNote);
        assert!(!warn.shadowed, "larger incoming note supersedes smaller earlier note");

        assert_eq!(book.totals().unwrap().get(&77).copied(), Some(900));
        let spendable = book.spendable_notes();
        assert_eq!(spendable.len(), 1);
        assert_eq!(spendable[0].meta, "large-second");
        assert_eq!(book.pick_spendable(Some(77)).unwrap().meta, "large-second");

        let c = book.classified_notes();
        assert_eq!(c[0].status, NoteStatus::Shadowed);
        assert!(!c[0].spendable());
        assert_eq!(c[1].status, NoteStatus::Unspent);
        assert!(c[1].spendable());
    }

    // Test (6): ordinary notes with distinct nullifiers are unaffected.
    #[test]
    fn dupnf_case6_distinct_nullifiers_unaffected() {
        let n1 = mk_entry(50, 501, 100, "n1");
        let n2 = mk_entry(50, 502, 250, "n2");
        let n3 = mk_entry(50, 503, 50, "n3-spent");

        let mut spent = BTreeSet::new();
        spent.insert(n3.nullifier);
        let book = ReceivedNoteBook::from_history([n1, n2, n3], spent);

        assert!(book.warnings().is_empty());
        assert_eq!(book.totals().unwrap().get(&77).copied(), Some(350));
        assert_eq!(book.spendable_notes().len(), 2);
        assert_eq!(book.pick_spendable(Some(77)).unwrap().meta, "n2");

        let c = book.classified_notes();
        assert_eq!(c[0].status, NoteStatus::Unspent);
        assert_eq!(c[1].status, NoteStatus::Unspent);
        assert_eq!(c[2].status, NoteStatus::Spent);
    }
}
