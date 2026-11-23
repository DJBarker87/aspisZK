# Round 55 -- the join premises against a pair of executions; the history without the lamport and fee-payer premises; the note link not reached

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND55-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND55-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND55-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND55-20261118-evidence/AXIOMS.md).

## Result

(1) done in part. The pair-level premises of `history54` (`k0 .. k7`, `cross`, `l0 .. l7`, the injectivity of the withdrawal's key table) have a satisfier from one pair of executions (`join_satisfier55`), on the branch in which the shared accounts hold the same lamports in both executions;
a page that was pre-funded before the deposit is such a branch. Where a third party credits a shared account between the two transactions, the premise `l_i` is false of that pair of executions (`credit_obstruction55`), and `history54` does not apply. The premise was restated on what the deposit changes:
`history55` drops `l0 .. l7`, gives the withdrawal its own lamport table, and shows that the deposit's post world and the withdrawal's entry world agree in owner and data at every key (`world_agreement55`); a transaction in the class `foreign` that changes lamports only
(`lamp_class55`) takes the failed transaction's rolled-back state to the withdrawal's before-state, and the four transactions are threaded into `sequence_solvency51` (`thread_history55`). The fee-payer premises (`fpD`, `fpW`, `payer`, `le`) were also dropped; the payer is any key.
`cross` stayed a premise: it excludes a withdrawal that pays out to the token account the deposit drew from, and for that coincidence the two witnesses' images at the shared key differ (`source_destination_obstruction55`); the restatement needs a re-parametrised withdrawal witness and was not done.
This is not a satisfier of the whole premise package: the adopted rows and the per-execution domain facts are taken as hypotheses, as in rounds 23 to 54.
(2) not reached. No Lean was written for the note link. What was found by reading the round 53 modules is in the section on item (2).
(3) not reached.

Six new modules, each compiled once in its final form in a capped slot (receipts in COMPILES.json); `origin/future-version` merged first. No old file is edited. Largest wall time 15.7 s (`AspisHistoryTop55`), largest peak RSS 5.05 GB resident (the cgroup peak is in the receipt), swap 0.

## (1a) The join premises against a pair of executions (`AspisJoinSatisfier55`)

* `join_satisfier55` (AspisJoinSatisfier55.lean:81). Given the deposit's eight infos `raw_d` with distinct keys, the withdrawal's seventeen infos `raw_w'` as its own deserialization gives them (distinct keys, its own lamport and data handles), the deposit's and the withdrawal's own lamport tables
  `lamD`, `lamW`, and the hypotheses `others` (a withdrawal account that is not one of the six shared accounts has no deposit account's key), `fresh` (no lamport handle of the deposit is a lamport handle of the withdrawal) and `valuesAgree` (at each shared pair `lamD` at the deposit's handle equals
  `lamW` at the withdrawal's handle), there are infos `raw_w` (equal to `raw_w'` except that the six shared accounts carry the deposit's keys, `PairWd55`) and one table (`MergeTable55`: `lamD` at the deposit's handles, `lamW` elsewhere) such that
  `k0 k1 k2 k3 k6 k7`, `cross`, the injectivity of the key table of `raw_w` and `l0 l1 l2 l3 l6 l7` hold, and the table reads each execution's own value at its own handles.
* What it establishes: the identifications of `history54` that pair the two executions are not extra constraints beyond "the shared accounts are the same accounts, the handles are separate cells, nobody changed their lamports in between, and the withdrawal's other accounts are not deposit accounts".
  The deposit's own effect on the shared accounts is none: the post records at the six shared accounts carry the table's value at the deposit's handle (`PostImages54`, `InfoCopy10`), so `valuesAgree` states that the withdrawal reads the lamports the deposit read. A pre-funded page is covered: no premise mentions the page's lamports.
* What it does not establish: the per-execution premises (adopted rows, `separation`, `nonzeroKeys`, the observation hypotheses) are not re-satisfied; the infos are not constructed (the `Rc` cells and `Pubkey` are opaque emitted types).
* `credit_obstruction55` (:160): if the table reads `lamD` at the deposit's handle `i` and `lamW` at the withdrawal's handle `j` and the two values differ, no table has equal values at the two handles. `credit_ne55` (:170): a credit of `d > 0` lamports makes the values differ.
  This is the branch in which a third party moves lamports into a shared account between the deposit and the withdrawal: `history54` has no model there.

## (1b) The restatement (`AspisLampClass55`, `AspisWorldAgreement55`, `AspisHistoryThread55`, `AspisHistoryTop55`)

* `lamp_class55` (AspisLampClass55.lean:39): a committed one-root transaction whose root is a call to a program `foreign` (not the Pool, not the Token program) with the atom `.atom s s'`, where `s'` has at every key the owner and the data of `s` and any lamports (`LampOnly55`), is in the class `foreign` of `TxClass51`
  with the empty receipts of `lamp_receipts55` (:35). The two atom rules of `ForeignRules44` (`rawForeignWrite16`, `OwnerRow44`) are proved from `LampOnly55`, not assumed. The execution relation `lampExec55` admits exactly the call from `s` to `s'`. `foreign_class51` is the case `s' = s`.
* `world_agreement55` (AspisWorldAgreement55.lean:43): the premises of `world_agreement54` with the three shared-record premises weakened to `SameOD55` (equal owner, equal data); conclusion at every key `k`: `SameOD55 (EntryWorld22 b cells lamports restW k) (w3 k)`. `lamp_only_of_agreement55` (:79) turns it into `LampOnly55`; `vault_amount_sameOD55` (:39): the vault amount depends on the data only.
* `thread_history55` (AspisHistoryThread55.lean:31): the deposit `TxOf42 rootD (Preimage42 rootD.pre fp prior none)`, the failed transaction `failedTx54 rootD.post fp bal`, the third-party transaction `LampTx55 foreign (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none)`, the withdrawal
  `TxOf42 rootW (Preimage42 rootW.pre fp bal2 none)` satisfy `Transactions13`, and `sequence_solvency51` gives `SolvencyConclusion4` for the four observation lists. Premises: the two class facts, `agree : ∀ k, SameOD55 (rootW.pre k) (rootD.post k)`, the payer facts at the deposit's post world.
* `history55` (AspisHistoryTop55.lean:77), `HistoryOutcome55` (:45). Before/after against `history54`:
  * removed premises: `l0 l1 l2 l3 l6 l7`, `fpD`, `fpW`, `payer`, `le`; added premises: `lamportsW`, `foreign`, `foreignPool`, `foreignToken`, `bal2`, `fpVault`; added antecedents after the `let`s: `payerD`, `leD` (the payer is System-owned in the deposit's post world and holds at least `bal`);
  * the deposit uses `lamports`, the withdrawal (its witness, its background `B`, its `Obs53`, its root) uses `lamportsW`;
  * conclusion: the worlds agree in owner and data (not equality); `Transactions13` for four transactions; `SolvencyConclusion4` for the four observation lists; vault amounts at five states `0, 1, 1, 1, 0` (before the deposit, after it, after the failed transaction, after the third-party transaction, after the withdrawal);
    the deposit and debit sums over the four observation lists are `1` and `1` (the third-party transaction has no receipts, `lamp_receipts55`).
  * With unchanged lamports the third-party transaction is a no-op and the round 54 history is the special case. The pair-level premises of `history55` (`k0 .. k7`, `cross`, `bg15`) are satisfiable on the branch of `join_satisfier55`; on the third-party branch (`valuesAgree` false) no premise of `history55` relates the two tables, so that branch is inside the theorem.
  * The third-party transaction in the history is existentially general: any foreign call that changes lamports and nothing else, at any keys. It does not model what the System program checks.

## What `cross` excludes (`AspisCrossObstruction55`)

`cross` says that any key equality between a deposit account and a withdrawal account is one of the six shared pairs. A user who withdraws to the token account the deposit drew from, or whose wallet appears among the withdrawal's accounts, violates it.
`source_destination_obstruction55` (AspisCrossObstruction55.lean:42): the deposit's post image of its source account is `TokenImage10 base token (Head14 mint b5) 0` (`b5`: the key bytes of the depositor's wallet, `KeyRoles14`), the withdrawal witness's entry image of its destination account is
`TokenImage10 base token (Head14 mint b4) 0` (`b4`: the key bytes of that account, `PrefixImages21` index 13); for a wallet and an account with different keys (and the adopted `poolPubkeyBytes` row) the two data differ, so for the coincidence of the deposit's account 4 with the withdrawal's account 13 the two worlds cannot agree at that key
whatever the lamports are. The restatement needs the destination image's owner field as a parameter of the withdrawal witness (every module that unfolds `PrefixImages21` index 13); not done. `cross` is a premise of `history55`, as of `history54`, and restricts the executions.

## Item (2): the note link, not reached

No Lean was written. By reading `WithdrawalValue53`, `CheckpointValue53`, `MarkerPlain53` and `Page53` (AspisWithdrawBase53.lean, round 53): the withdrawal's anchor root, its nullifier digest, its change commitment and the checkpoint's global root are all the one digest `z`, and `z` is the page's first retained root,
placed there by the deposit witness before the deposit's leaf is appended. The deposited leaf enters the lane tree at the append and its root is the page's third retained root. So, in the shape of `history54` and `history55`, the withdrawal's anchor root is not a root of a tree that contains the deposited leaf, and the link is not a premise to discharge but a different statement:
(a) the Merkle membership of the leaf digest in `next` with the path from the append (second leaf of a lane tree: left sibling the first leaf, higher siblings the empty roots), to be proved from the emitted `append_one_core_v1` through the round-3 carry and reconstruction lemmas (`carry_one_body3`, `carry_done_body3`, `reconstruct_nonfull_root_from_level_loop` with a
non-empty-chain body lemma that does not exist yet); (b) a withdrawal witness whose anchor root is a parameter read at the page's third slot, separate from the change-commitment digest that routes the lane, which re-parametrises the round 53 tower (`AspisWithdrawBase53` and every module that unfolds `WithdrawalValue53`, `CheckpointValue53`, `MarkerPlain53`, `Page53`, `PrefixImages21`).
Neither (a) nor (b) was started; the hypothesis `history55` does not yet discharge any premise of the withdrawal witness.

## Item (3): not reached

General amounts `A, d, w`: the images of both witnesses use the literal amounts `0` and `1` (`TokenImage10 .. 0#u8`, `.. 1#u8`); nothing was changed.

## What this does not establish

* The withdrawn note is still not the deposited note; the nullifier and the change commitment are not tied to the deposit.
* Not a satisfier of the whole package: adopted rows and per-execution domain facts are hypotheses; the two executions' infos are not constructed.
* `cross` is a restriction of the executions (the coincidence branches are not covered); the withdrawal witness is unchanged.
* The third-party transaction is the generic lamport-only foreign class; the System program's own checks are not modelled. The vault's initial record is a premise (`Initial11`); one lane at index 1 to 2, the V1 registry branch, amounts 0 and 1 only.
* The primitive observation hypotheses and the adopted rows are premises, as in rounds 23, 53, 54; no physical instantiation; the verifier's soundness and release artifacts are untouched.

## Hypotheses of this round, with classes

PREMISES.md (full table). Raised limits: one declaration-scoped `set_option maxHeartbeats 800000 in` on `history55`, with its reason in the comment above it (the same composition exceeded 200000 heartbeats in round 54; the value is kept). No other module raises a limit.

## Resources and validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Every compile attempt, final or not, ran in its own capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`): 18 attempts, 6 final receipts in COMPILES.json,
10 earlier attempts that stopped on elaboration errors (a reserved word as a binder name, a missing `open`, a missing simp step, an `exact` after a closing `simp`, list-cancellation steps) and 2 earlier successful compiles of sources later edited (a comment, an import); none of the 12 is a receipt. No attempt exceeded the cap.
Round 54's stopped `history54` attempt (BFIX54-AspisHistoryTop54-173614, exit 143 after the stop) ran inside such a scope: MemoryMax 8 GiB, MemoryHigh 6 GiB, MemorySwapMax 0, wall 7:09, resident set 11.3 GB (including the mapped objects), cgroup peak 6.96 GB, no oom kill;
every `BFIX54-AspisHistoryTop54-*` attempt has the same limits. `#print axioms` for every new theorem in AXIOMS.md (only `propext`, `Classical.choice`, `Quot.sound` and pinned emitted declarations). No old module was recompiled; no concrete hash, tree or recurrence was evaluated.

## Handoff

Established: `join_satisfier55`, `credit_obstruction55`, `lamp_class55`, `world_agreement55`, `thread_history55`, `history55`, `source_destination_obstruction55`. Assumptions retained: those of `history54` minus `l0 .. l7` and the fee-payer premises, plus the new DOMAIN premises listed. Remaining: the note link (membership of the leaf digest in `next`; a withdrawal witness with a separate anchor root),
the coincidence branches excluded by `cross`, general amounts, the V2 branch and a general lane index, the physical instantiation.
Next deliverable: the Merkle membership of the deposited leaf digest in `next` (a path statement proved from the emitted append), then the withdrawal tower with the anchor root as a parameter.

landing check exits 0.

Status: target not yet established.
