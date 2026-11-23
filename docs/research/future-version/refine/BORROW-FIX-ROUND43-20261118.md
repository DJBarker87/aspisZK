# Round 43 -- the sequence theorem over the six kinds, failed transactions and foreign transactions

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND43-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND43-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND43-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND43-20261118-evidence/AXIOMS.md).

## Result

Deliverables (1) and (2) are complete; deliverable (3) stopped at a compiled threading obligation. Four new modules, each
compiled once in its final form (earlier failed attempts, which stopped on elaboration errors, are not committed receipts).

## (1) The classification `TxClass43` (AspisTxClass43.lean:106)

`TxClass43 pool token key t rss : Prop` has three constructors.

* `kind x vault`: `x : Tx41 pool token t rss` with `x.vault = key`. `class_physical43` (line 131) gives
  `PhysicalTransaction` from `(layer2_all_kinds41 x).1`.
* `failed`: `t.1.committed = false`, `rss = []`, `FailedTransactionRow43 system t.1`, `preprocess13 system t.1`,
  `system ≠ token`, and the vault Token-owned in `t.1.before`.
  The row (AspisFailedRow43.lean:28) is the owner's corrected wording as a relation between `before` and `rolledBack`: there
  are a fee payer and an optional nonce account, both System-owned before; every owner is unchanged; every balance other than
  the payer's is unchanged and the payer's does not increase; every data field other than the nonce account's is unchanged.
  `failed_vault_data43` (line 39): the data of an account that is not System-owned is unchanged. The row alone is not enough
  for `PhysicalTransaction`: its first conjunct `(entry key).copied_data = (before key).copied_data` needs the validator
  preprocessing relation `preprocess13` (the same contract hypothesis `TxFacts41` carries), and "the vault is neither payer nor
  nonce account" needs the vault to be Token-owned in `before`. Both are listed as added facts, not hidden in the row.
* `foreign`: a committed transaction, every root of which is a call tree with no call to the Pool and none to the Token
  program (`ForeignOnly43`), with the adopted data frame `rawForeignWrite16` at each atom (`ForeignWrites43`), the vault
  Token-owned at each atom, the error-abort row `AllCallsSucceeded`, the tree wiring `Endpoints4`, and the shared transaction
  facts. Proof: `frames_foreign43`, `scope_foreign43`, `nested_foreign43`, `tokenEffects_foreign43`, `rootSuccess43`, by
  induction on the tree, then `class_physical43`.
  Which adopted row makes the vault unchanged: the unpassed-account row (`RuntimeCpi.unpassedAccountsAt18`) is NOT what does
  it. As formalised it equates a reached call's whole `pre` and `post` states, while `Frames4` constrains every atom of the
  tree, and its adopted wording is about CPIs. The Token-owned data frame `rawForeignWrite16` gives the atom-level statement for
  any Token-owned account whether or not it is passed, so "the vault is not passed" is not used and the class is wider than
  that condition. No adopted row states the tree wiring for a foreign program (`wiring`), and the row that would keep the vault
  Token-owned inside a foreign tree (`RuntimeOwnerChange8`) is labelled pending in its source file, so those two facts are
  premises.

Satisfiability (AspisThreading43.lean): `failed_class_witness43` builds a failed transaction that pays a fee and advances an
optional System-owned nonce account and puts it in class `failed`; `fee_differs43` shows that when the fee lowers the payer's
balance its `rolledBack` differs from its `before` (the old whole-state equality would reject it); `fee_rollback_row43`
(AspisFailedRow43.lean:61) is the row-level statement. `foreign_class_witness43` builds a committed one-root transaction whose
root is a call to a program that is neither Pool nor Token and puts it in class `foreign`.

## (2) `sequence_solvency43` (AspisSequence43.lean:28)

For `pool token key`, `initial` with `initial.copied_data.deref.val.length = 165`, a list `ts`, `observations`, `before`, `after`
with `before key = initial`, `Transactions13 ts before after` and `List.Forall₂ (TxClass43 pool token key) ts observations`:
`SolvencyConclusion4 pool token key observations before after`. Proof: `layer2_proved7` applied to the list of facts
`class_physical43`. Premises by class are in PREMISES.md. The adopted rows bundle, row S and row E occur only inside the
`kind` constructors of the kinds that use them.

## (3) The three-transaction witness: stopped

A deposit, a failed transaction and a withdrawal cannot be threaded from round 42's inhabitants. `Transactions13` requires the
deposit's `after` to be the failed transaction's `before` and the failed transaction's `after` (its `rolledBack`) to be the
withdrawal's `before`. `thread_obligation43` (AspisThreading43.lean:99) proves what that forces for
`TxOf42 root1 (Preimage42 root1.pre ..)`, a failed transaction `f` under the corrected row, and
`TxOf42 root3 (Preimage42 root3.pre ..)`: there are a payer and a nonce key of `f` such that the deposit root's `post` and the
withdrawal root's `pre` agree at every owner, at every balance other than the two payers', and at every data field other than
the two nonce accounts'. The round 42 theorems conclude existentials over the images of their own roots (`next_lane_image`,
`rootBytes`, the withdrawal's `l` and `nextImage`), and the deposit's final state and the withdrawal's entry state are built
from those independent existentials, so neither conclusion fixes the agreement. A threaded sequence needs one joint witness in
which the deposit's output lane, page and vault images are the withdrawal's input images (with the withdrawal's own Merkle and
nullifier data), which is a new construction and was not attempted. `thread_obligation43` does not show the agreement false.
Threading of the failed class alone is not an obstacle: a failed transaction's `before` is free, so `[failed, t]` and
`[t, failed]` thread whenever the relevant fee and nonce edits are applied to the neighbour's state; no such sequence was
built here.

## Not covered

Multi-instruction Pool transactions; committed transactions with a Pool root other than the six one-instruction kinds;
committed transactions with a direct Token-program root or a Token CPI inside a foreign tree; the proof verifier's soundness;
release artifacts. Not modelled: the fee amount (only "the payer's balance does not increase"), nonce advancement semantics,
the vault's lamports. The `kind` constructors keep the limits of round 42 (System-created kinds inhabited at transaction level
on the create_account branch only). Rows S and E remain undischarged candidate rows.

## Validation

`origin/future-version` fetched; already contained in the branch. Environment X21, pin 25693841f3e, lane overlay first, then the
read-only overlays (ordered list in LEAN-PATH.txt). Four new Lean modules, each compiled once in its final form on the build
host in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0); receipts in COMPILES.json; largest 1.7 s wall, 4.9 GB peak
RSS. No old module was recompiled; no old file was edited. `#print axioms`: AXIOMS.md. No raised limits.

## Handoff

Established: `TxClass43`, `class_physical43`, `sequence_solvency43`, `failed_class_witness43`, `foreign_class_witness43`,
`thread_obligation43`. Assumptions: those of round 41's constructors, plus for `failed` the row, `preprocess13`, `system ≠ token`,
vault Token-owned; for `foreign` the data frame at atoms, owner at atoms, error-abort, wiring. Remaining blocker: a joint
deposit and withdrawal witness for the threading, rows S and E. Next deliverable: that joint witness, or the fee and nonce
relation of `preprocess13`.

landing check exits 0.

Status: target not yet established.
