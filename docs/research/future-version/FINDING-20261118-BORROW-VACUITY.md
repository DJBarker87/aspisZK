# Finding 18 November 2026: the borrow contract is over-quantified, and sequence-level theorems are SUSPENDED

Status: target not yet established. Found by the soundness lead's STATE-RAW round 15 joint-satisfier attempt
(37347c71f1b, refine/STATE-RAW-ROUND15-RECORD.md); confirmed by the lead (zk-73) from the contract text.

## The defect

lean/refine/contracts/S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean:13-18 states, for a state map `data`:

    ∀ a guard release bytes, try_borrow_data a = .ok (.Ok guard, release) → deref guard = .ok bytes → bytes = data a.key

The quantifier ranges over EVERY AccountInfo value, not over the handles of one instruction occurrence, and
try_borrow_data is a pure function of the handle. Instantiating the contract at two states data₁ and data₂ forces
data₁ k = data₂ k for every key k with any successfully borrowable handle. A real deposit changes the lane counter
between two root instructions, so a premise conjunction that instantiates the contract at two or more distinct states
has no real satisfier. Any theorem with such premises is VACUOUS for real executions. The contract's docstring already
restricted it to "pre-CPI reads, not stale cells across a state-changing invocation", but the Lean statement did not
encode that restriction.

## What is suspended until the scope audit reports (~/aspis-lead-infra/audits/BORROW-STATE-AUDIT.md)

Do not cite any of the following as non-vacuous, in the pin record, the owner report or a landing message:
- STATE-RAW no_double_spend_solvency12/13, successful_asq8_is_spend14 when used across roots, and every
  sequence-level STATE-RAW fact (F5 onward, where instantiated per root);
- VAULT-CONFIG committed_sequence13;
- VAULT-CONS committed_sequence_solvency17 / AspisVaultSequenceSolvency17;
- the lead's STATE lane (rounds 1-11) sequence results, where they instantiate the contract per root.
Single-occurrence results that instantiate the contract at exactly one state are not affected. Earlier reports that
called VAULT-CONFIG and VAULT-CONS "complete" are SUPERSEDED, pending the audit.

## Expected repair

State the read per occurrence: quantify over the handles of the current instruction's accounts slice, against the
data each handle carries at that occurrence, plus an entry-data clause per occurrence in the style of EntryOwner. The
lead's assessment is that this is a corrected ENCODING of the already-adopted SDK borrow row ("a successful borrow reads
the account's current bytes"), and strictly weaker than the defective statement. So it needs no new trust, only a
report. If the audit shows that an entry-data runtime clause is needed beyond the SDK row, it goes to the owner as a
named row.
