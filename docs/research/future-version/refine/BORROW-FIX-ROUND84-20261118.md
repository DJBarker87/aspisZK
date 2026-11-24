# BORROW-FIX round 84 — checkpoint join handoff

Status: target not yet established. This round concerns the first-checkpoint path: `has_checkpoint = false`, next checkpoint sequence zero, and `master_codec3`. No new theorem or counterexample was established. The source-shaped checkpoint run and composed withdrawal witness remain open.

The existing [planning join](../lean/refine/AspisCheckpointPlanningJoin83.lean:10) takes the master and lane decoder equations and the array observations as hypotheses. The [decoder and roots helper](../lean/refine/AspisCheckpointDecoderRoots73.lean:13) supplies a lane array with an explicit list of eight lane states and a root mapping. The [master boundary](../lean/refine/AspisCheckpointMasterBoundary76.lean:13) supplies the master decoder equation from an image and account observations. The missing application must identify the decoder's master-key bytes with the master identity's pool bytes, use the table's indexed lane accounts, and derive the planner's lane binding, order, bounds, and canonical-root conditions from the eight lane values. These conditions have not been discharged together.

The handler also needs the selected checkpoint key when applying the reuse step. `checkpoint_planning_join83` returns the planned images but does not expose `planned.checkpoint = ck.key`; [checkpoint_account_plan82](../lean/refine/AspisCheckpointAccountPlan82.lean:12) does expose that equation. A completed join must retain or recover it before combining the address/reuse selection with `checkpoint_reuse77`, `checkpoint_zeroed78`, and `checkpoint_writes78`. The table's entry checks and payer/System precheck also remain to be joined. The reuse branch executes no System CPI in `checkpoint_reuse77`; item 32 adopts row R, and item 33 adopts the array rows. No runtime call-tree result is claimed here.

## Item 31 scope and stopping point

Stopped in item 1 before a compiled table instantiation of the planning join. `checkpoint_run_success77` was not proved. Item 2 was not reached: `joint_load64` and the later withdrawal stages were not composed over the same table. Item 31 remains suspended. No compile was launched, and no earlier compile was repeated. No background job was started. The next deliverable is the complete first-checkpoint handler join with the same table and image values, followed only on success by the withdrawal composition.

landing check exits 0.

Status: target not yet established.
