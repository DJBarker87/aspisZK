# Round 56 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisWithdrawOwner56.lean | withdrawal_delta56 | propext, Classical.choice, Quot.sound | 22 |
| AspisWithdrawOwner56.lean | settle56 | propext, Classical.choice, Quot.sound | 30 |
| AspisWithdrawOwner56.lean | token_plan56 | propext, Classical.choice, Quot.sound | 30 |
| AspisWithdrawBase56.lean | marker_valid56 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawBase56.lean | checkpoint_request_bindings56 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawLoad56.lean | request_accounts56 | propext, Classical.choice, Quot.sound | 21 |
| AspisWithdrawLoad56.lean | load_relative56 | propext, Classical.choice, Quot.sound | 24 |
| AspisWithdrawRelativePrefix56.lean | relative_prefix56 | propext, Classical.choice, Quot.sound | 55 |
| AspisWithdrawGeneral56.lean | withdrawal_result_validation56 | propext, Classical.choice, Quot.sound | 1 |
| AspisWithdrawValues56.lean | continuation_values56 | propext, Classical.choice, Quot.sound | 20 |
| AspisWithdrawObservations56.lean | Obs56 | propext, Classical.choice, Quot.sound | 33 |
| AspisWithdrawComplete56.lean | complete_observed56 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawCoherentWitness56.lean | relative_coherent56 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawJointWitness56.lean | relative_whole_and_consistent56 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawV1Class56.lean | tx_class56_withdrawalV1 | propext, Classical.choice, Quot.sound | 72 |
| AspisTreeMembershipClimb56.lean | rec_zero_body56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeMembershipClimb56.lean | rec_one_body56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeMembershipClimb56.lean | rec_end56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeMembershipClimb56.lean | rec_loop_climb56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeMembership56.lean | reconstruct_two56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeMembershipTop56.lean | leaf_membership56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeAppendIndex56.lean | append_index56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeAppendIndex56.lean | valid_le56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeAppendIndex56.lean | append_ne_cap56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeAppendIndex56.lean | old_index_one56 | propext, Classical.choice, Quot.sound | 0 |
| AspisTreeAppendIndex56.lean | membership_of_append56 | propext, Classical.choice, Quot.sound | 0 |
| AspisWorldAgreement56.lean | world_agreement56 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistoryTop56.lean | history56 | propext, Classical.choice, Quot.sound | 72 |
