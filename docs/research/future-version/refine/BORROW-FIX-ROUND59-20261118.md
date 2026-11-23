# Round 59 -- the checkpoint class without `occurrence`, the plan stage of the checkpoint instruction, and what the round 56 withdrawal reads against what the checkpoint writes; history59 and general amounts not built

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND59-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND59-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND59-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND59-20261118-evidence/AXIOMS.md).

## Result

(1) `occurrence` is removed from the checkpoint witness and replaced by a premise of the class `AtSuccessfulSites26` (identification of the physical root's direct children for the successful source run). It is not derived from the observation hypotheses; the obstruction is compiled and the minimal runtime row is stated below. No new runtime row is used.
(2) Done as far as the plan stage and the written value: the lane states, `Global57 r G`, the stored global root, the field-by-field stored value, the account written and its key. The comparison with the round 56 withdrawal found three differences, so the round 56 tower cannot read what the emitted checkpoint stores (findings below).
(3) `history59` not built. (4) Not reached.

Where this round stopped: after item (2) and the findings it produced. `origin/future-version` merged first. No old file is edited. Ten new modules, each with one final clean compile in the X21 environment.

## Item (1): `occurrence`

### What the rounds 23 and 53 route does, read from the sources
The deposit and withdrawal Layer 1 antecedents (`Antecedent26`, `Antecedent16`) contain the shape of the physical root's direct children as a premise stated for the successful source snapshots: `AtSuccessfulSites26` (AspisDepositLayer1Statement26.lean:64), with the System calls described by `PrefixShape26` (:42). The round 32 review classes that kind of premise as identification 4(c) of the join statement, "not a row". The observation hypotheses `Obs14` and `Obs53` constrain the source side (the primitive SDK and runtime results of the run); the joint satisfiers then exhibit a root that meets the antecedent. Nothing in them derives the tree from the run.

### What is proved (AspisCheckpointSites59.lean)
* `AtSitesCk59` (:49): conditional on the successful source run, the root is a Pool call `.call ix infos sg b a true (CkBody59 sys rest)` with `sys` at most three successful System calls and `directCalls22 rest = []`. `CkBody59 sys rest = sys.foldr .seq rest` (the shape of `Body26`).
* `foreignOnly_of_sysChildren59` (:82): every direct CPI of the body is a System call, row S and success of all calls give `ForeignOnly43 pool token body`.
* `tx_class59_checkpoint` (:105): the statement of `tx_class58_checkpoint` with `occurrence`, the log and the four builder rows replaced by `sites : AtSitesCk59 ...`. The conclusion is `TxClass58` through the constructor `checkpoint`, as before.
* `occurrence_not_forced59` (:162): a root body that is one successful call to the Token program satisfies row S (which speaks of System calls only) and `AllCallsSucceeded`, is not in `ForeignOnly43`, is not `SysChildren59`, and is not covered by the empty log of a run. So no other premise of the class constrains the tree's direct children; the observation hypotheses, which speak only of the run, cannot supply the premise either.
* `ckRoot_sites59` (:181): the structural fixture of round 58 satisfies `AtSitesCk59`.

### What is not established, and the minimal row
The premise `sites` is an identification premise, as in the deposit and withdrawal antecedents. It is not derived. The satisfiability of the whole premise set by a source-shaped run of the emitted instruction is not shown (see item 3). If the owner wants the tree-shape premise discharged rather than carried as an identification premise, the minimal runtime row, in the style of rows E, S, F, G and H, is one sentence: "A program makes no calls except the ones its own code asks the runtime to make." Only the direction needed here is used: every direct call below a program's call is one the program's code requested.

### The two externals on a concrete run
* `find_program_address` needs no new row: the adopted SdkAddressDerivation row, as its projection `poolFind10`, gives the consistency of the address and the bump (used in `same_account59`). Success of the call at the given seeds is not a row (the descending search can fail); it is an observation, as the successes of the other externals are in `Obs14` and `Obs53`.
* `Array.each_ref` needs a Lean contract. The Pool trust map lists it under the adopted row CoreArraySliceOps ("members incl. new: array each_ref"), but no contract file existed. Drafted, not adopted: `AspisContracts.CoreArraySliceOps.arrayEachRef59` (contracts/CoreArraySliceOps_arrayEachRef59.lean), plain words: "Taking a reference to every element of an array returns, without failing, the references to those elements in the same order." The Pool's `core.array.Array.map` also had no contract: the adopted `arrayMap` is stated for the verifier's constant. Drafted copy for the Pool's constant: `arrayMapPool59` (contracts/CoreArraySliceOps_arrayMapPool59.lean). Both are used only as hypotheses.

## Item (2): the plan stage

* `global_root_of_ok59` (AspisGlobalOk59.lean:19): `pool_v1_pair_forest_global_root_v1 roots = ok g` gives `Global57 (fun i => roots[i]) g` with no canonicality premise.
* `plan_stage59` (AspisCheckpointPlanStage59.lean:57): from `plan_pair_forest_checkpoint_accounts_v1 program master lanes ck = ok (Ok planned)`: the decoded master `mv`, the eight decoded lane states `ls`, the outputs of `each_ref` and `map`, the global root `G`, the address and bump from `pool_v1_pair_forest_checkpoint_address`, the plan, the fresh-PDA preparation; the two images in `planned` are the encodings of `plan.next_master` and `plan.checkpoint`; `planned.master = master.key`, `planned.checkpoint = addr`. No row, no external evaluated.
* `plan_stage_rows59` (AspisCheckpointPlanRows59.lean:50): with the two draft array rows: `Global57 (fun i => ls[i].tree.root) G`, `plan.checkpoint.global_root = G` (via `plan_checkpoint57`), the stored sequence is the master's next checkpoint sequence, the next master has `has_checkpoint = true`.
* `plan_value59` (AspisCheckpointPlanValue59.lean:40) and `lane_seq_val59` (:22): the stored checkpoint value is `bump, pool, deployment_domain, next_checkpoint_sequence, G, laneSeq` with `laneSeq[i] = lanes[i].tree.next_leaf_index` for every lane; the next master has `has_checkpoint = true`, `last_checkpoint_lane_sequences = laneSeq`, the same identity.
* `checkpoint_run_plan59` (AspisCheckpointRunPlan59.lean:29): from a successful run of `process_pair_forest_checkpoint_with_runtime_v1`: the master account is `accounts[0]`, the checkpoint account `accounts[9]`, the plan call returned `Ok planned`, the create call returned `Ok created` with the final runtime state, and the final call `write_checkpoint_accounts_v1 ai1 ai len planned.checkpoint_image planned.next_master_image` returned `Ok ()`.
* `fresh_key59`, `checkpoint_run_stored59` (AspisCheckpointRunStored59.lean:20, :38): with the adopted `poolPubkeyEq` and the two draft rows: the checkpoint account's key is the computed address `addr`, the image written to it is the encoding of `Stored59 G pool deployment bump seq laneSeq` with `Global57` of the decoded lane roots giving `G`, and the master image written is the encoding of a master with `has_checkpoint = true` and `last_checkpoint_lane_sequences = laneSeq`.
* `same_account59` (AspisCheckpointReadWrite59.lean:33): with the adopted `poolFind10` and `poolAsRef10`, `create_program_address (CheckpointSeeds19 masterBytes seq bump) program = ok (Ok addr)`; the account the withdrawal derives from the stored master bytes, sequence and bump is the address the checkpoint instruction computed. `read_image59` (:49): a decoded value equal to the stored value has the stored image.

What it does not say: what `write_checkpoint_accounts_v1` leaves in the accounts' data (the write relation of the physical model is not applied), and that the lane decode returns the lane the deposit wrote (the decode of `decode_checkpoint_lanes_box_v1` is not evaluated).

### FINDINGS: the round 56 withdrawal does not read what the checkpoint writes (AspisCheckpointReadWrite59.lean)
The brief asked that every image that is read be the image its writer writes. Three differences, each compiled:
1. Master. `tx_class56_withdrawalV1` fixes the withdrawal's master as `MasterValue12 ...`, which has `has_checkpoint := false`, next checkpoint sequence 0. The master the emitted checkpoint writes has `has_checkpoint = true` (`plan_checkpoint57`, `plan_value59`). `master_checkpointed_not_M12` (:89): the written master is never `MasterValue12 ...`.
2. Checkpoint sequence. `CheckpointValue56` has `checkpoint_sequence = 1`. From a master with next checkpoint sequence 0 (as `MasterValue12`) the stored sequence is 0. `checkpoint_value56_sequence59` (:116).
3. Lane sequences. `CheckpointValue56` has all eight lane sequences 1. The stored value has `laneSeq[i] = lanes[i].tree.next_leaf_index`; the tower's lane has `next_leaf_index = 2` (`indexTwo`). `checkpoint_value56_unreachable59` (:99): for a lane at index 2 the stored value is never `CheckpointValue56 g m d b`, for any `g m d b`.
So `history56`'s withdrawal reads a master and a checkpoint value that no run of the emitted checkpoint instruction can have written, in addition to the anchor correction of round 57. This is a modelling restriction of the round 56 tower (its images were chosen before a checkpoint was in the history), not a counterexample to the Pool. The corrected tower needs the withdrawal's master to be the next master of the plan (`has_checkpoint = true`, next sequence the successor, `last_checkpoint_lane_sequences = laneSeq`) and its checkpoint value to be `Stored59 G ...` with the stored sequence and lane sequences as parameters.

## Item (3): history59

Not built. Blockers, in order: (a) the tower correction just stated (new master and checkpoint value parameters through the withdrawal's load, completion and class modules of rounds 53 to 56, which are not edited); (b) `r lane = next.root` from the runs needs the decode of the lane account the checkpoint reads to return the lane image the deposit wrote (`decode_checkpoint_lanes_box_v1` goes through `decode_lane_account_from_program_invariant_v1` and `Vec.push`, `into_boxed_slice`, `try_from`, none evaluated); (c) a source-shaped run of the checkpoint instruction as a satisfier is not exhibited (the decode of the master and lane accounts, `find_program_address` and the creation helper need observations of the kind of `Obs14`). `anchor = G` follows once (a) is done: the stored global root is `G` (`checkpoint_run_stored59`) and the withdrawal compares its anchor with the checkpoint's `global_root`.

## Item (4): general amounts

Not reached.

## Hypotheses

PREMISES.md, with the class of each. No raised limit in any module. No adopted row is changed. New hypotheses: `sites` (identification premise replacing `occurrence`); the two draft rows `arrayEachRef59` and `arrayMapPool59` (hypotheses only, not adopted).

## Resources and validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Every compile attempt ran in its own capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`): 35 attempts. 10 final receipts in COMPILES.json; the other 25 are not receipts: 22 are elaboration or parse errors in sources later edited, including one compile of an earlier `AspisCheckpointRunPlan59` that contained a placeholder proof and one repeat of an unchanged failing source made to read the error text; 3 are probes of definitions with no theorem. One comment-only edit of `AspisCheckpointSites59` (a line reference) was recompiled; its receipt is the one listed. Largest wall time 4.4 s, largest cgroup peak 0.45 GB, swap 0. `#print axioms` for every new theorem is in AXIOMS.md: only `propext`, `Classical.choice`, `Quot.sound` and constants declared in the pinned emission's external files; no `sorryAx`, no `ofReduceBool`. No old module was recompiled. No concrete hash, tree or recurrence was evaluated. No background job was left running.

## Handoff

Established: `tx_class59_checkpoint` (the class from a successful run and the identification premise, no `occurrence`), `occurrence_not_forced59`; `global_root_of_ok59`; `plan_stage59`, `plan_stage_rows59`, `plan_value59`, `checkpoint_run_plan59`, `checkpoint_run_stored59` (what the instruction reads, stores and writes); `same_account59`, `read_image59`; the three findings against the round 56 tower.
Assumptions retained or added: the classed premises of PREMISES.md; replaced: `occurrence` by `sites`; added: two draft array rows (hypotheses).
Remaining: the corrected withdrawal tower (master and checkpoint value as parameters), the decode of the lane accounts returning the deposit's lane image, a source-shaped run of the checkpoint instruction, `history59`, general amounts.
Next deliverable: the withdrawal tower with the master of `plan.next_master` and the checkpoint value `Stored59 G ...` as parameters, composed with `checkpoint_run_stored59` for the anchor; then the lane decode.

landing check exits 0.

Status: target not yet established.
