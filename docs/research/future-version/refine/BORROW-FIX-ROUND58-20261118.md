# Round 58 -- the checkpoint-update instruction as a transaction class with its vault frame, the System-only log of its run, and the leaf's path to the global root; history58 and general amounts not reached

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND58-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND58-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND58-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND58-20261118-evidence/AXIOMS.md).

## Result

(1) Done as a class and a conditional witness; no concrete run of the emitted instruction is exhibited (see "What is not established"). The vault frame of a Pool root whose only calls are System calls is proved; the log of any successful run of `process_pair_forest_checkpoint_with_runtime_v1` is shown to contain only the four System builders; the two are joined by one occurrence premise.
(2) Not reached. One conjunct of the corrected `history58` is proved separately: the leaf's path to the global root (`leaf_to_global58`).
(3) Not reached.

Where this round stopped: after item 1 and the path conjunct of item 2. No `history58`, no change to the withdrawal tower, no general amounts. `origin/future-version` merged first (fast-forward). No old file is edited; `TxClass51` is an inductive in an old file, so the new constructor lives in a new inductive `TxClass58` that contains `TxClass51` as its constructor `old`.

## Item (1)

### The class and the frame (AspisCheckpointClass58.lean)
* `TxClass58` (:70): constructors `old (c : TxClass51 ...)` and `checkpoint`. `checkpoint` is the class `foreign` of `TxClass51` with the root's program the Pool in place of a program that is neither the Pool nor the Token program: the root is a Pool call (`poolRoot`), everything below it is in `ForeignOnly43 pool token` (`bodyOnly`: no call to the Pool and none to the Token program), the trace is `Raw6`, and the adopted atom rules `ForeignRules44 token ix.program_id body` hold below the root.
* `checkpoint_step58` (:37): for such a root, with `Inv44 initial key root.pre`: `RootFacts50 pool token key root` (Endpoints4, Frames4, Nested4, TokenEffects50, Scope4) and `Inv44 initial key root.post`. The vault's data and owner are unchanged by the whole root. Proof: `frames_owner44` (AspisOwnerDerive44.lean:86) applied to the body with `cur := ix.program_id` (the Pool) and ancestors `[] ++ [ix.program_id]`; Nested4, TokenEffects and Scope4 from `ForeignOnly43` by the round 43 lemmas.
* `class_facts58` (:90), `physical_seq58` (:113), `sequence_solvency58` (:130): the statements of `class_facts51`, `physical_seq51`, `sequence_solvency51` with `TxClass58`; `old` is `class_facts51`, `checkpoint` goes through `committed_assembly50`.
* The frame holds through the adopted owner-only data frame (`rawForeignWrite16`: its condition is `current ≠ token`, with no exclusion of the Pool) and the RuntimeOwnerChange8 projection. It does not use "the vault is not among the twelve accounts" and the round does not claim that. Row S (`SysBodies26`) is used in the witness below for what it adds that the owner-only frame does not: no call below a System call, which `ForeignOnly43` needs. The frame covers the vault's data and owner (what `Inv44` and `Frames4` state), not its lamports.

### The log of the emitted run (AspisCheckpointLog58.lean)
* `Sys4 ix` (:24): `ix` is the output of create_account, transfer, allocate or assign of the pinned System-interface builders. `SysLog58` (:34): every record of a log is `Sys4`.
* `sys58_processor_create_or_allocate_pda_copy_v1` (:173), `sys58_pair_forest_create_checkpoint_account_if_needed_v1` (:186), `sys58_pair_forest_process_pair_forest_checkpoint_with_runtime_v1` (:199): each emitted function preserves `SysLog58` under the logging runtime. `SafeIx` (AspisVaultCallSafety.lean) also admits Token instructions with tag 12 or 18 and the three seeded System builders; these theorems are strictly stronger on the checkpoint path. Proof: the step tactics of the `safe_*` theorems with `SysLog58` in place of `GoodLog` (a copy of `source_chain` with its own primitive lemmas and `sys4_good`), applied to the emitted bodies.
* `checkpoint_log_system58` (:214): from `process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r = ok (answer, out)` for any runtime `inst`: there is a log with the logged run equal to `ok (answer, (out, log))` and every record `Sys4`.
* `sys4_program58` (:228): with the four adopted builder rows, a `Sys4` instruction has the System program as its program.

### The witness (AspisCheckpointWitness58.lean)
* `LogCalls58 log body` (:35): every direct CPI of the root's body is the instruction of a record of `log`.
* `foreignOnly_of_log58` (:47): from `LogCalls58`, a `Sys4` log, the builder rows, `pool ≠ system`, `system ≠ token`, row S for the body and success of all calls: `ForeignOnly43 pool token body`.
* `tx_class58_checkpoint` (:79): the one-root transaction `TxOf42 root (Preimage42 ...)` of a Pool root `call ix infos sg b a true body` is in `TxClass58 pool token key initial` for any vault `key`, from: a successful run of the emitted instruction under any runtime; `occurrence` (every direct CPI of the body is a logged instruction of that run); row S; success of all calls; `Raw6`; the adopted atom rules; the program identifiers; and the fee/nonce domain facts of `preprocess42`. Every premise is classed in PREMISES.md.

### The premises together (AspisCheckpointSatisfier58.lean)
`checkpoint_class_satisfier58` (:54): a one-root transaction whose root is a Pool call with the body `seq (System call, atom body, nothing changed) (atom writing data at an account `k1` that is not Token-owned)` is in `TxClass58` through `checkpoint`, with `Raw6` for the execution relation that admits exactly those two calls (`ckRaw58`), `ForeignOnly43`, `ForeignRules44`, and `AllCallsSucceeded`; `ckBody_rowS58` shows the body satisfies row S. This shows the structural premises of the class and of `tx_class58_checkpoint` do not contradict one another. It is not a run of the emitted instruction: the System call changes nothing and the Pool atom is one arbitrary write.

### What is not established
* No concrete input is shown on which `process_pair_forest_checkpoint_with_runtime_v1` succeeds. Its path includes `plan_fresh_program_pda` and `pool_v1_pair_forest_checkpoint_address` (`find_program_address`, an external) and `core.array.Array.each_ref`, which has no contract row; a successful-run satisfier needs observation hypotheses of the kind of rounds 28 and 38 and the new row. The premise `run` of `tx_class58_checkpoint` is therefore not known to be satisfiable by a source-shaped run.
* `occurrence` is a new premise: it is one direction of the proposed, not adopted `RuntimeCpi.children28` row for this one function. Nothing in the repository instantiates it for the checkpoint instruction.
* The Pool-level writes of the instruction (the checkpoint and master images, the payer's lamports, the owner change of the new checkpoint account) are not described: the class asks only the adopted owner-only rules of them. What the withdrawal reads from the checkpoint account is not related to what `write_checkpoint_accounts_v1` writes.

## Item (2): the anchor and the path

`history58` (deposit, failed transaction, third-party credit, checkpoint instruction, withdrawal, with the anchor the checkpoint's stored global root) was not built. It needs, beyond item 1: a checkpoint run whose stored image is the image the withdrawal's tower reads (the checkpoint value in the tower, `CheckpointValue56`, carries the lane roots' lane sequences as well as the root); the world of the checkpoint instruction between the third-party credit and the withdrawal's entry world; and the eight lane decodes of `plan_pair_forest_checkpoint_accounts_v1`, whose map over the lane states is `core.array.Array.map` (contract row `arrayMap`, hypothesis only) after `core.array.Array.each_ref` (no row).

What is proved toward it: `leaf_to_global58` (AspisLeafToGlobal58.lean:22). With the premises of `leaf_membership56`, `Global57 r G` (the emitted combiner over eight lane roots gave `G`) and `r lane = next.root`: `next.next_leaf_index = 2` and there are a node `c` with `pool_v1_tree_parent frontier[0] leaf = ok c`, `Climb56 empty 1 c next.root` and `LanePath57 lane next.root G`; that is, the leaf's path to `G` is `leaf_membership56` followed by `lane_path57`. `Global57 r G` and `r lane = next.root` are hypotheses here, not derived from a checkpoint run. `history56` stays superseded on its anchor as recorded in round 57.

## Item (3): general amounts

Not reached; the images of both witnesses still use the literal amounts `0` and `1`.

## Hypotheses

PREMISES.md, with the class of each. No raised limit in any module. No adopted row is changed. New hypotheses: `occurrence` (above), and in `leaf_to_global58` the two conjuncts `Global57 r G`, `r lane = next.root`.

## Resources and validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Every compile attempt ran in its own capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`): 11 attempts, 5 final receipts in COMPILES.json; the 6 others are not receipts: five elaboration errors in sources later edited (tactic shape of the log lemmas, a reserved word, a constructor nesting in the satisfier) and one compile of an earlier, shorter `AspisCheckpointLog58`, later extended. Largest wall time 5.2 s, largest cgroup peak 0.42 GB, swap 0. `#print axioms` for every new theorem is in AXIOMS.md: only `propext`, `Classical.choice`, `Quot.sound` and constants declared in the pinned emission's external files; no `sorryAx`, no `ofReduceBool`. No old module was recompiled. No concrete hash, tree or recurrence was evaluated. No background job was left running.

## Handoff

Established: `checkpoint_step58`, `class_facts58`, `sequence_solvency58` (class `TxClass58` with the checkpoint constructor and the vault frame from the adopted owner-only rules); `checkpoint_log_system58` (every CPI of a successful run is one of four System builders); `tx_class58_checkpoint` (the class from a run, the occurrence link, row S and the adopted rules); `checkpoint_class_satisfier58` (the structural premises are consistent); `leaf_to_global58` (path to the global root).
Assumptions retained or added: the classed premises of PREMISES.md; new: `occurrence`.
Remaining: a successful-run satisfier for the emitted instruction (observations for the address hash, the new `each_ref` row, `occurrence` instantiated); what the instruction writes to the checkpoint account and the master, related to what the withdrawal tower reads; `history58`; general amounts.
Next deliverable: the plan stage of the checkpoint instruction (`plan_pair_forest_checkpoint_accounts_v1`): from its success, the lane states, `Global57 r G` with `r i` the decoded lane roots, and the stored checkpoint value with `global_root = G`.

landing check exits 0.

Status: target not yet established.
