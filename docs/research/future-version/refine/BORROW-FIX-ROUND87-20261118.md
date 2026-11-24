# BORROW-FIX round 87 — checkpoint handler join

Status: target not yet established. No new theorem or compile is claimed in this round.

Items A and B were completed in round 86: [`checkpoint_planning_join86`](../lean/refine/AspisCheckpointPlanningJoin86.lean) and [`checkpoint_decoders_on_table86`](../lean/refine/AspisCheckpointDecodersOnTable86.lean). Their statements, assumptions, source hashes, X21 path and successful compile receipts are in the [round 86 record](BORROW-FIX-ROUND86-20261118.md) and its linked evidence. Those compiles were reused, not rerun. Both are local emitted-source helpers on the first-checkpoint path; neither proves a successful handler run. Owner item 32 adopts row R, and item 33 adopts the Array::each_ref and Array::map rows; neither establishes the remaining run observations.

Item C, `checkpoint_run_success86`, remains open. The [join notes](BORROW-FIX-ROUND87-20261118-evidence/JOIN.md) identify the concrete connections still needed. In particular, no successful checkpoint run, composed withdrawal witness, or counterexample is claimed. Item 31 remains suspended. No background job was started.

landing check exits 0.

Status: target not yet established.
