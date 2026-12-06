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

## Extension, 18 November 2026 (later): the VAULT-CONS arithmetic contract contradicts a positive transfer

Status: target not yet established. Found by BORROW-FIX round 2 (soundness lead; branch aspis/borrow-fix-20261118 at
76ef270e2f8, refine/BORROW-FIX-20261118.md, lead review of round 2) while building the joint satisfier for VAULT-CONS
solvency. Confirmed by the landing lead from the text of the definitions. It is the third defect of one family: a pure
emitted result is related to a universally quantified physical state.

### The defect

lean/refine/AspisVaultPoolArithmetic16.lean 15-20 defines

    unsignedExec16 u infos = fun ix b => if invoke ix infos = .ok (.Ok ()) then some (u ix infos b) else none

and signedExec16 likewise. Whether the call "succeeds" depends only on the pure SDK result for (ix, infos), not on the
state b. The contract poolArithmetic16 then asserts amountEffect3 for these, and amountEffect3
(AspisVaultAmountEffect3.lean) holds for EVERY before-state whose account at the key is an initialised non-native
token account. Take one successful TransferChecked of a positive amount n between distinct accounts, and a before-state
whose source holds zero: the checked equation reads b + n = 0. So

    poolArithmetic16 token u s  and  one successful positive transfer between distinct accounts  imply  False.

Compiled in the X21 environment: raw_positive_transfer_zero_stop2, unsigned_arithmetic_positive_stop2,
signed_arithmetic_positive_stop2 (AspisVaultOccurrenceArithmeticStop2.lean), and, at the emitted five-account copy
boundaries of the deposit and the withdrawal settlement, positive_deposit_copy_preflight_stop2 and
positive_withdrawal_copy_preflight_stop2 (AspisVaultOccurrencePreflightStop2.lean).

This is a defect of the contract ENCODING. It is not a counterexample to SPL Token, to the Pool, or to solvency.

### What is suspended in addition

Every result with a poolArithmetic16 premise is vacuous for any execution that contains a successful positive transfer,
which includes every deposit and every withdrawal:
- VAULT-CONS round 16 PER-TRANSACTION results: AspisVaultRootAccounting16, AspisVaultPoolAccounting16,
  AspisVaultTransactionAccounting16 (roots_accounting16 through per_committed_transaction16);
- through them committed_sequence_conservation17 and committed_sequence_solvency17, already suspended above;
- the solvency conjuncts of STATE-RAW no_double_spend_solvency12/13.
Do not cite any of them as non-vacuous. The scope audit of 18 November (refine/BORROW-STATE-AUDIT-20261118.md)
classified the per-transaction arithmetic lemmas as SAFE; that classification is SUPERSEDED for everything that takes
poolArithmetic16 as a premise. Records and merge messages that call VAULT-CONS solvency established, landed or
complete are SUPERSEDED: it is not established for any execution containing a successful positive transfer.

The release target is unchanged.

### Next

The soundness lead is running a read-only class audit of every contract and Exec-style definition of this shape on
future-version and the lane branches, the verifier side included (~/aspis-lead-infra/audits/PURE-STATE-CLASS-AUDIT.md).
Its first table is the list of affected results not yet suspended. The arithmetic repair, an occurrence-scoped
re-encoding of the adopted SPL-LEGACY-EXEC21 row, follows the audit. No result of this family is to be called
re-established without a joint real-shaped satisfier of its whole premise conjunction, with changing data and a
positive transfer.

## Second extension, 18 November 2026 (evening): the class audit widens the suspensions to the payment path

Status: target not yet established. Source: refine/PURE-STATE-CLASS-AUDIT-20261118.md (soundness lead; a read-only
inspection of source and records at ca43a62e71c and the lane tips, nothing compiled) and the section "Class audit and
its consequences" of refine/BORROW-FIX-20261118.md.

The common shape: the emitted Lean is pure, so a hypothesis that relates the result of an opaque external function
to a physical state, occurrence or time that is universally quantified and not tied to the function's arguments
cannot describe two real situations that share arguments and differ in state.

### Newly suspended

1. P1-ACC whole-handler and payment results: terminal_handler_final_step, terminal_process_final_step,
   payment_process_final_step, physical_payout_without_extraction_bound19. Their premise is
   "for every state, copyTwoData execute (physicalPostData post state)" (AspisPaymentProcess.lean 49,
   AspisPaymentPhysicalBound19.lean 97, AspisPoolWholeHandlerStep.lean 55, AspisPoolWholeProcessStep.lean 44; the
   landing lead read these four binders). The copied bytes are fixed by the pure result, and the premise equates them
   with the post-state reached from every before-state. That this cannot hold on a real settlement, given the retained
   frame, is the audit's argument and has not been compiled. Records that give these results refinement credit for the
   real payment path are SUPERSEDED. The physical payout bound is among them.
2. P1-ACC marker and local copy results of rounds 33, 35 and 36: seed_log_copy, created_marker_log_fields,
   marker_log_fields, full_fold_marker, root_marker_size, seed_creation_physical, marker_creation_physical,
   marker_stage_thread. Suspended by contract shape (a copy asserted at every predecessor inside the contract); the
   individual theorems have not each been read. "MARKER done" is SUPERSEDED.
3. Suspended PENDING A COMPILED CHECK: STATE-RAW F7 (foreign_fold10, f7_same_trace10, preprocessing_scope10) and
   VAULT-CONS non-Pool arithmetic (nonPool_accounting16, nonPool_physical_amount16). The shape is new: one
   argument-free stack-height result is required to be non-top at every nested Pool node, which would exclude any
   successful top-level call in the same interpretation. This is the audit's reading only; BORROW-FIX round 3 compiles
   it first.

### Not suspended, with their limit

Local results that use the global borrow contract once (P1-ACC identity and terminal settlement steps, VAULT-CONFIG
terminal configuration, STATE-RAW local endpoints) are classed restrictive but consistent for one snapshot. They earn
no credit for a changing execution and must not be composed across entries until re-encoded. A statement with a
single displayed state binder is not thereby unaffected, because the old borrow contract quantifies over every handle.

### Not affected, per the audit

The verifier-side Rust-level bound and the P1-PARSE pinned gate, NULLIFIER's returned-nullifier equality, CAMPAIGN's
model bound, COMPLETE's statement, and the redirect-resistance lane (model only). The audit says not to suspend by
import association.

### Repair

One form for the class: one reached occurrence, its own pre and post state, provenance explicit. The audit finds each
repair is a re-encoding of an already adopted row and proposes no new row. Order: occurrence contracts for arithmetic
and stack height, then the consumers with the joint satisfier first: VAULT-CONS, the P1-ACC payment path, STATE-RAW,
VAULT-CONFIG. The release target is unchanged.

## Third extension, 18 November 2026 (night): the adopted atomicity row is stated too strongly

Status: target not yet established. Found by the soundness lead while correcting the Layer 2 solvency statement
(BORROW-FIX rounds 5 and 6), after the landing lead pointed out that the transaction model itself keeps fee and nonce
effects on failure. Confirmed by the landing lead from the row's text. The row belongs to the landing lead's STATE
lane (round 6) and was adopted by the owner as OWNER-DECISIONS-20261118 item 3.

### The defect

lean/refine/AspisStateRuntime6.lean 37-42 defines

    RuntimeAtomic6 transaction := transaction.committed = false -> transaction.after = transaction.before

with the comment "literal whole-account equality, including lamports. It does not silently replace before with
Transaction21.entry (the post-fee endpoint)". Item 3 records it as "a failed transaction changes no account".

That is false of every real failed transaction. The fee is deducted from the fee payer before execution, and the
fee-subtracted fee payer (and the advanced nonce account, for a durable-nonce transaction) are exactly the accounts
that are committed when execution fails (Solana documentation, transaction pipeline and durable nonces; the fee payer
must be a System-owned account). The transaction model already says so in its own comment
(AspisTransactionRealisation21.lean 52-55: "rolledBack retains the runtime-specified fee/nonce effects on failure.
Neither is silently equated to the original pre-state").

So a theorem that takes RuntimeAtomic6 at a failed transaction has a premise no real failed transaction satisfies.
For a real sequence that contains a failed transaction, such a theorem says nothing. The row is true as intended for
every account other than the fee payer and a nonce account; the defect is the over-strong encoding and the over-strong
sentence, not Solana's behaviour and not the Pool.

### Results that take the row as a hypothesis

From a search of lean/refine at future-version 90021d1f554 (22 declarations in 12 files):
- AspisStateRuntime6: failed_transaction_unchanged, failed_transaction_fields, atomic_iff;
- AspisStateRuntimeTests6: structural_joint_satisfier (a model instance with no fee, so not real-shaped),
  atomic_endpoint_violator;
- AspisStateRawDesign1 failed_recorded1; AspisStateRawInduction11 failed_interval11; AspisStateRawCommitted11
  attempts_induction11; AspisStateRawSpendInduction13 failed_interval13; AspisStateRawSpendCommitted13
  attempts_induction13;
- AspisVaultTransaction2 failed_transaction_configuration, committed_before_unconstrained; AspisVaultTerminalWrite7
  failed_configuration_bytes7; AspisVaultTerminalConfig8 terminal_configuration8, terminal_failed_configuration8;
  AspisVaultTransactionScope9 arbitrary_roots_gap9; AspisVaultPoolHandlers12 handler_custody_freeze12,
  failed_custody_freeze12; AspisVaultTransactionSequence13 committed_sequence_initial_none13, failed_transaction13;
  AspisVaultSequenceSolvency17 committed_sequence_solvency17, failed_transaction_amount17.
Nineteen further files name the row or failed_transaction_unchanged without one of these as their own hypothesis; they
inherit through the results above.

Effect: every statement of the form "a failed transaction preserves X" among these, and every sequence result that
admits failed transactions through this row, is SUSPENDED for sequences that contain a failed transaction. Most of
the sequence results were already suspended by the earlier parts of this finding; the new suspensions are the
failed-transaction preservation results of STATE round 6 and the VAULT-CONFIG and VAULT-CONS failed-transaction
lemmas. A sequence with no failed transaction does not use the row. "Markers survive failed transactions" as reported
on 18 November is SUPERSEDED until restated.

### Correction

The row's wording is to be corrected by the owner (it is an adopted row, so the leads do not reword it): a failed
transaction changes nothing except that the fee is still taken from the fee payer and, for a durable-nonce
transaction, the nonce account is advanced; both are System-owned accounts; no other account changes. In the Lean it
becomes a relation between before and rolledBack, not an equality. The consumers need only its consequence for
accounts that are not the fee payer or a nonce account (the Token-owned vault, Pool-owned markers and state).
A real-shaped satisfier for any premise set that uses the corrected row must contain a failed transaction whose fee
payer's lamports decrease. The release target is unchanged.
