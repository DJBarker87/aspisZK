# Round 54 -- the deposit witness with its images identified; the account agreement; the deposit, failed transaction, withdrawal history

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND54-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND54-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND54-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND54-20261118-evidence/AXIOMS.md).

## Result

(1) done. `relative_whole_and_consistent54` is the round 23 ExistingSamePage deposit witness with the page's first retained root a parameter `z`, the lane, page, root and next-lane images identified as definite values,
and the deposit's post state computed from its pre state. (2) done, as the statement that the deposit's post world equals the withdrawal's entry world at every key (`world_agreement54`, instantiated in `history54`).
(3) done for the executions the two witnesses describe: `history54` threads deposit, failed transaction, withdrawal through `Transactions13` into `sequence_solvency51` and evaluates the vault amounts `0, 1, 1, 0`
and the deposit and debit sums `1` and `1`. No conflict between the images was found: the images agree wherever the two witnesses share an account.
Everything is conditional on the same primitive observation hypotheses as rounds 23 and 53, and on the identifications listed in PREMISES.md. The withdrawn note is not identified with the deposited note (below).

16 new modules, each compiled once in its final form in a capped slot (receipts in COMPILES.json). `origin/future-version` merged first. No old file is edited. Largest wall time 1 min 5 s
(`AspisWithdrawCoherentWitness54`), largest peak RSS 6.7 GB (resident, including mapped objects; the cgroup peak is in the receipt), swap 0.

## (1) The deposit witness (`AspisDepositPage54`, `AspisDepositPost54`, `AspisDepositLoad54`, `AspisDepositWhole54`, `AspisDepositWitness54`, `AspisDepositClass54`)

* `select_relative54` (AspisDepositPage54.lean:23): `select_relative14` with the first retained root `z` (canonical) in place of `ZeroDigest11`, and the page image the definite value
  `PageImage13 laneBytes (digestEncoderBytes z) (digestEncoderBytes lane.tree.root)` (the encoders' returned bytes, `digest_encoder_returns`). `page_splices54` (line 49): the page after the deposit's two writes
  (root bytes over [128,160), then `3, 0` over [56,58)) is exactly `PageImage52` with the new root as third root.
* `first_tree_valid54`, `deposit_next54`, `LoadFacts54`, `load_relative54` (AspisDepositLoad54.lean:34, 60, 117, 142): `load_relative14` with one more conjunct. The loaded lane tree (index 1) passes the emitted `validate_with_empty_roots`;
  the loaded lane image is `laneBytes3 .. tree`; the appended tree `next` has index 2, canonical root and frontier, the frontier shape for 2, passes the validator, is the emitted append of the note's leaf digest to the loaded tree,
  `inputs.append.root = next.root`, and the image the deposit writes is `laneBytes3 .. next` (`deposit_next_counter46`'s argument with the whole image instead of its counter); the commitment, its lane, the leaf digest are the emitted
  `pool_v1_note_commitment`, `pool_v1_pair_forest_deposit_lane_v1`, `single_output`, `leaf_digest` results; the master image is the encoder's result for `inputs.master`; the loaded tree's root is canonical.
* `whole_relative54` (AspisDepositWhole54.lean:23): `whole_relative14` with `z`, those facts, `pageImage` and `rootBytes` as definite values, and `Chosen10 .. = (plan instruction, inputs.next_lane_image, PageAppend12 rootBytes)`.
* `post_images54` (AspisDepositPost54.lean:116), `PostImages54` (line 26): the world after the deposit (`FinalAfter10`) at the eight entry keys and at every other key: the lane's record with its data the written image; the page's record with its data
  `PageImage52 (bytes 1) (enc z) (enc lane.tree.root) rootBytes`; source and vault the `SourceCopy10`, `VaultCopy10` records; master, mint and the other two accounts unchanged; every other key the background `rest`.
* `relative_whole_and_consistent54` (AspisDepositWitness54.lean:37): `relative_whole_and_consistent23` with `z`, `zc`, the identified images, `PostImages54` as one more conjunct under the observation hypotheses, and the background `rest` bound after the
  images (`exists images, .. /\ forall rest, ..`: the images do not depend on it).
* `tx_class54_existing` (AspisDepositClass54.lean:27): the same witness in the class `kind` of `TxClass51` for every fee payer, prior balance, nonce and initial image of the vault (round 53's proof).

Before/after against round 23: two new parameters `z`, `zc`; `rest` moved from a premise to a binder after the images; conclusion strengthened by the identifications and `PostImages54`; no premise removed. At `z = ZeroDigest11` the page is round 23's.

## (2) The account agreement (`AspisWorldAgreement54`)

`world_agreement54` (AspisWorldAgreement54.lean:24): for the deposit's eight accounts `a` and the withdrawal's seventeen `b`, with `Shared54` (line 21) the six shared accounts (master `a 0`/`b 0`, lane `a 1`/`b 2`, page `a 2`/`b 3`, mint `a 3`/`b 11`, vault `a 6`/`b 12`,
Token program `a 7`/`b 15`), `EntryWorld22 b cells lamports restW = w3` at every key, given the shared records, the shared keys and no other key coincidence, a deposit-only account (`a 4`, `a 5`) having in `restW` its post record, a withdrawal-only account having in `restD` its entry record,
and the two backgrounds agreeing elsewhere. A statement about functions only.

To make the withdrawal's images identifiable the withdrawal tower is restated with two more conjuncts, the encoder's result for the master and `l = laneBytes3 ..` (`load_relative54w`, `relative_prefix54w`, `relative_coherent54w`, `relative_whole_and_consistent54w`,
`tx_class54_withdrawalV1`; AspisWithdrawLoad54.lean:20, AspisWithdrawRelativePrefix54.lean:23, AspisWithdrawCoherentWitness54.lean:31, AspisWithdrawJointWitness54.lean:25, AspisWithdrawV1Class54.lean:29); the proofs are round 53's with the two conjuncts passed through,
no premise is changed. In `history54` the images at the six shared accounts are shown equal: master (both encoder results for the same value), lane (`laneBytes3` at the appended tree), page (`PageImage52` at `z`, the lane's previous root and the new root,
`pageEq'`), mint, vault (`TokenImage10` amount 1, both heads equal through the key bytes), Token program (empty data). The images in the two witnesses at the withdrawal-only accounts are taken from the withdrawal; no image is chosen.
The failed transaction in between changes only the payer's lamports (`FeeRollback43`); because `Preimage42 s fp bal none = FeeRollback43 s fp bal none`, the equality of the roots is exactly the equality of the withdrawal's entry world with the failed transaction's rolled-back world.

## (3) The history (`AspisHistoryThread54`, `AspisHistoryParts54`, `AspisHistory54`, `AspisHistoryTop54`)

* `thread_history54` (AspisHistoryThread54.lean:34): for two roots with `rootD.post = rootW.pre` and their `TxClass51` facts, the three transactions `TxOf42 rootD (Preimage42 rootD.pre fp prior none)`, `failedTx54 rootD.post fp bal` (no instruction; `FeeRollback43`), `TxOf42 rootW (Preimage42 rootW.pre fp bal none)`
  satisfy `Transactions13`, and `sequence_solvency51` gives `SolvencyConclusion4`.
* `receipts_dep54`, `receipts_wd54`, `contribution_dep54`, `contribution_wd54` (AspisHistoryParts54.lean:28, 38, 49, 56): the effective receipts of each root are its one Token call under the Pool call; contributions `(1,0,0)` to the vault for the deposit and `(0,1,0)` for the withdrawal.
* `DepOnlyWorld54`, `WdOnlyWorld54` (AspisHistory54.lean:49, 56): the two backgrounds as definite functions of the witnesses' images. `HistoryOutcome54` (line 116): `rootD.post = rootW.pre`, `Transactions13`, `SolvencyConclusion4`, the vault amounts at the four states, the two sums.
* `history54` (AspisHistoryTop54.lean:29): instantiates the two class theorems (`tx_class54_existing`, `tx_class54_withdrawalV1`) at a lane digest `z` that routes to the lane of the deposit's commitment, builds the backgrounds in the order deposit images, `R`, withdrawal images, `B`, proves the six identifications and the agreement,
  and concludes `HistoryOutcome54`. Evaluated: `vaultAmount1` at the states before the deposit, after it, after the failed transaction, after the withdrawal is `some 0, some 1, some 1, some 0` (the deposit and the withdrawal move one unit; the vault starts empty: the
  images of the witnesses fix amount 0 before and 1 after the deposit); `sequenceSum17 (deposits16 ..) = 1` and `sequenceSum17 (debits16 ..) = 1` over the three transactions' receipts.

## What this does not establish

* The withdrawn note is not the deposited note. The withdrawal's public values are all `z`; no Merkle membership of the deposited commitment in the lane tree is proved, and the withdrawal's nullifier and change commitment are not tied to the deposit. What is shared is the lane (the lane of the deposit's commitment is the lane `z` routes to), its tree after the append, the page, the master, the mint, the vault.
* The fee payer is a key outside both account sets with a System-owned background record; the withdrawal's own signer account is an entry account and is not the transaction's fee payer here. The failed transaction has an empty instruction list and its cause is not modelled.
* The vault's initial record is a premise of the sequence theorem (`Initial11`), as in rounds 50 and 51; amounts are the witnesses' literal ones (0, then 1, then 0), not general `A, d, w`.
* One lane of index 1 to 2 and the V1 registry branch only; the V2 branch, a general index, other deposit kinds, a deposit after a withdrawal, multi-deposit histories are not covered.
* The primitive observation hypotheses (`Obs14`, `Obs53`, borrow-carried, clone) and the adopted rows are premises, as in rounds 23 and 53; the physical instantiation of the executions is not built; the verifier's soundness and release artifacts are untouched.

## Hypotheses of this round, with classes

PREMISES.md (full table). New premises of `history54`: `k0 .. k7`, `cross`, `l0 .. l7`, `bg15`, and the fee-payer facts `rest0, fp, prior, bal, fpD, fpW, payer, le`. Retained: every premise of the round 23 and 53 theorems. Raised limits: two declaration-scoped `set_option maxHeartbeats 800000 in`, on `relative_coherent54w` and `history54`, each with its reason above it.

## Validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). 16 new Lean modules, each compiled once in its final form in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`); receipts in COMPILES.json; `#print axioms` for every new theorem in AXIOMS.md
(only `propext`, `Classical.choice`, `Quot.sound` and pinned emitted declarations). No old module was recompiled. Compiled kernel evaluations: none new.
Two compile attempts of `history54` were stopped and are not receipts: the first elaboration of its statement ran seven minutes at about 11 GB resident and was stopped; the cause was `n#usize` array-type literals elaborated in a context of about eighty hypotheses, and the replacement is the named image types `Img..._54`
(AspisHistory54.lean). Statement-bisection variants started during that search were stopped on the host and are not receipts.

## Handoff

Established: the theorems named above. Remaining: the link between the deposited note and the withdrawn note (membership of the deposited leaf, nullifier and change), general amounts, the withdrawal's signer account as fee payer, the V2 branch and a general lane index, the physical instantiation of the executions and the observation hypotheses.
Next deliverable: the note link, starting from the withdrawal's public values (all `z` here) and the Merkle membership of the deposited leaf digest in `next`.

landing check exits 0.

Status: target not yet established.
