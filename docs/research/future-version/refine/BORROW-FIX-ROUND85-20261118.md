# BORROW-FIX round 85 — checkpoint join handoff

Status: target not yet established. The intended witness is for the first-checkpoint path: `has_checkpoint = false`, next checkpoint sequence zero, and `master_codec3`. No new theorem or counterexample was established.

The emitted handler performs a second `plan_fresh_program_pda` after `plan_pair_forest_checkpoint_accounts_v1` returns. To apply the already proved reuse selection at that second call, the join must retain the equation `planned.checkpoint = ck.key`. The conclusion of [checkpoint_planning_join83](../lean/refine/AspisCheckpointPlanningJoin83.lean) does not retain that equation; [checkpoint_account_plan82](../lean/refine/AspisCheckpointAccountPlan82.lean) does. The application of the latter must share its pure plan, encodings, address, master and lane decoder results, and roots with the table-level application. This source inspection is not a proof of that application.

The outstanding table instantiation must connect the master image and `checkpoint_master_from_image76` to the same master key bytes used by `checkpoint_decoder_roots73`. It must derive the planner's lane binding, order, bounds and root canonicality from the eight decoded lane values and the root mapping. It must then combine the wire and table gates, payer and System precheck, reuse selection, zeroed validation and writes into `checkpoint_run_success77`. The reuse branch performs no System CPI in `checkpoint_reuse77`. Item 32 adopts row R; item 33 adopts the array rows.

## Item 31 scope and stopping point

Stopped in item 1 before a compiled table instantiation. `checkpoint_run_success77` was not proved. Item 2 was not reached: `joint_load64` and the later withdrawal stages were not composed over the same table. Item 31 remains suspended. No compile was launched, no previous compile was repeated, and no background job was started. Existing results and their validation are recorded in [round 83](BORROW-FIX-ROUND83-20261118.md) and its [compile receipts](BORROW-FIX-ROUND83-20261118-evidence/COMPILES.json), and in the earlier round records. The next deliverable is the complete first-checkpoint handler join, followed only on success by the withdrawal composition.

landing check exits 0.

Status: target not yet established.
