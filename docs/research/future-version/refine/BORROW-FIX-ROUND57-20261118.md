# Round 57 -- the checkpoint-update instruction read from the emitted Pool code; the global root is a combiner over eight lane roots, not a lane root; the plan and the combiner proved; the class witness, history57 and general amounts not reached

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND57-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND57-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND57-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND57-20261118-evidence/AXIOMS.md).

## Result

(1) Partly done. The emitted Pool code has a checkpoint-update instruction separate from the withdrawal (lines below). Three facts about it are proved (`global_root57`, `global_root_shape57`, `plan_checkpoint57`, `lane_path57`). The witness in `TxClass51` is not built.
(2) Not reached, and the statement as worded in the brief is corrected (next section).
(3) Not reached.

Where this round stopped: after the emitted-code reading and the four theorems of item 1. No `TxClass51` constructor, no `history57`, no general amounts. Nothing from rounds 1 to 56 is edited.

## Correction: the checkpoint's root is not `next.root`

The brief asks for `history57` with "the checkpoint's root equal to `next.root` as a proved conjunct". That statement is not what the emitted code computes, so it cannot be proved and is replaced.

Emitted lines (Pool `Funs.lean`, as emitted for the pin):
* `pair_forest.plan_pair_forest_checkpoint_accounts_v1` decodes the master and all eight lane accounts (`decode_checkpoint_lanes_box_v1`), maps each lane state to its tree root (`lane_roots`), computes `global_root ← pool_v1_pair_forest_global_root_v1 lane_roots`, and passes `global_root` to `plan_pool_v1_pair_forest_checkpoint_v1`.
* `pair_forest.pool_v1_pair_forest_global_root_v1` (Rust `pair_forest.rs:299-313`) is: `a2 = tree_parent(r0,r1)`, `a5 = tree_parent(r2,r3)`, `a8 = tree_parent(r4,r5)`, `a11 = tree_parent(r6,r7)`, `a14 = tree_parent(a2,a5)`, `a17 = tree_parent(a8,a11)`, result `tree_parent(a14,a17)`.
* The Rust comment on `plan_pool_v1_pair_forest_checkpoint_v1` (doc comment of the function at `pair_forest_accounts.rs:522`): "the caller supplies the global root computed by the separately reviewed forest combiner".

So the checkpoint's `global_root` is the root of an eight-leaf tree whose leaves are the eight lane roots, three node hashes above the lane root `next.root`. It equals `next.root` only if the node hash maps eight inputs, one of which is `next.root`, to that same input. That is not a consequence of anything in the model, and no proof of it is possible; a compiled counterexample would need the concrete hash, which is not evaluated here (a recurrence of that size is not reduced).

Consequence for round 56 (a correction of the round 56 record, which is superseded on this point): `history56` takes the anchor root of the withdrawal to be `next.root`, the lane's tree root, and `hg : ckr = anr` is then `rfl`. The Pool does compare the anchor with the checkpoint's `global_root` (round 56, EMITTED-CHECK), but a checkpoint written by the emitted checkpoint-update instruction holds the combiner's output, not a lane root. `history56` is therefore a theorem about a withdrawal whose checkpoint holds a lane root, a state the emitted checkpoint-update instruction does not produce. The deposit-to-withdrawal link of round 56 holds at the level of the leaf's path to `next.root` (`leaf_membership56`, unchanged); the corrected link for a real run is: the withdrawal's anchor root is `G` with `Global57 r G` and `r lane = next.root`, and the leaf's path to `G` is `leaf_membership56` followed by the three levels of `lane_path57`.

## Item (1): the emitted instruction

`pair_forest.process_pair_forest_checkpoint_with_runtime_v1` (Rust `pair_forest.rs:3499-3544`), a Pool instruction with 12 accounts (`POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT`): master at index 0, the eight lanes at 1 to 8, the new checkpoint at 9, payer at 10, system program at 11. In order: decode the instruction data; exact account count; `require_unique_accounts`; `require_payer_and_system_program`; `plan_pair_forest_checkpoint_accounts_v1` (above, including the plan, the checkpoint address from the master key and `next_checkpoint_sequence`, the encodings of the next master and the checkpoint); `plan_fresh_program_pda`; `create_checkpoint_account_if_needed_v1` (when the PDA is system-owned: a CPI through `create_or_allocate_pda_copy_v1` to the System program); `checkpoint_zeroed_data_len_v1`; `write_checkpoint_accounts_v1` (writes the 192-byte checkpoint image and the 384-byte next master image). The plan fails with `DuplicateCheckpoint` when a master with a checkpoint sees no lane sequence progress, and with `LaneSequenceDecreased` when one decreased.

Effect on the vault, read from these lines: no Token program call; the only CPI is the System program's create or allocate for the checkpoint account (payer lamports to the new account); the only account data written are the checkpoint and the master. The vault token account is none of the twelve accounts. This is a reading of the emitted code, not a Lean theorem: the class (it would be a Pool root call that is neither one of the six kinds of `Tx49` nor a `foreign` call, since `foreign` excludes the Pool) needs a new constructor of `TxClass51` with its `PoolRules45`/`Raw6` trace and the vault-frame argument for a Pool root whose CPIs are System calls only, which is the same size of tower as the withdrawal and was not started.

What is proved (all in `AspisRefine.PoolHash57`; each module compiled once in its final form):
* `Global57 r g` (AspisGlobalRoot57.lean:20): the six node hashes and the root hash of the combiner, over `r : Fin 8 → Digest12`. `global_root57` (:43): for canonical lane roots the emitted combiner succeeds with a canonical `g` and `Global57` holds (index reads, the `Array.make` reads and the seven `tree_parent` calls evaluated symbolically; every hash succeeds by `tree_parent_success`). `global_root_shape57` (:70): any successful result of the emitted combiner satisfies `Global57`.
* `plan_checkpoint57` (AspisCheckpointPlan57.lean:29): every successful run of the emitted `plan_pool_v1_pair_forest_checkpoint_v1` returns a plan whose checkpoint has `global_root` equal to the argument, `bump` equal to the argument, `checkpoint_sequence = master.next_checkpoint_sequence`, `master = master.identity.pool`, whose next master has `has_checkpoint = true`, and `master.initialized_lane_mask` is the all-lanes mask. All branches of the emitted function are split (the lane sequence reads, the progress branch, the overflow branch, the validation of the next master); the failing branches are excluded by the success hypothesis.
* `lane_path57` (AspisLanePath57.lean:23): from `Global57 r g`, for every lane `i`, three emitted node hashes with siblings, the node on the left or right according to the bits of `i`, lead from `r i` to `g` (`LanePath57`).

What these do not establish: that a checkpoint account holding `G` exists in any run (the instruction's decode, account checks, fresh-PDA plan, System CPI, zeroed-length check and the byte writes are not proved); that the lanes' stored roots are the trees of any deposit; the class constructor and its vault frame; anything about the verifier's use of the anchor.

## Item (2): history57

Not reached. The corrected conjunct is `Global57 r G ∧ r lane = next.root ∧ (anchor of the withdrawal) = G`, with the leaf's path as `leaf_membership56` followed by `lane_path57`; it needs the checkpoint-update witness and the replacement of the anchor premise of `tx_class56_withdrawalV1` (which would receive `G` for `anr` and `ckr`, instead of the lane root).

## Item (3): general amounts

Not reached; the images of both witnesses still use the literal amounts `0` and `1`.

## Hypotheses

PREMISES.md. Every theorem is generic; the hypotheses are the canonicality of the eight lane roots (DOMAIN) and the success of the emitted function being described. No adopted row, observation hypothesis or contract hypothesis is used. No raised limit in any module.

## Resources and validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). `origin/future-version` merged first. Every compile attempt ran in its own capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`): 15 attempts, 3 final receipts in COMPILES.json; the 12 others were elaboration errors and compiles of
sources later edited (a skeleton, tactic changes, a header comment); none is a receipt. Largest wall time 5.4 s (`AspisCheckpointPlan57`), largest peak cgroup memory 0.42 GB, swap 0. `#print axioms` for every new theorem in AXIOMS.md: only `propext`, `Classical.choice`, `Quot.sound`. No old module was recompiled; no concrete hash, tree or recurrence was evaluated.

## Handoff

Established: `global_root57`, `global_root_shape57`, `plan_checkpoint57`, `lane_path57`, and the correction that the checkpoint's root is the combiner output over the eight lane roots. Assumptions: canonical lane roots; the success of the emitted functions described.
Remaining: the checkpoint-update instruction's execution (decode, accounts, fresh PDA, System CPI, writes) and its `TxClass51` constructor with the vault frame; `history57` with `anr = ckr = G`; general amounts; the other items listed in the round 56 record.
Next deliverable: the checkpoint-update witness, starting from `process_pair_forest_checkpoint_with_runtime_v1`, with the class named by its effect on the vault (the Pool root call whose only CPI is a System call), then `history57` over the corrected anchor.

landing check exits 0.

Status: target not yet established.
