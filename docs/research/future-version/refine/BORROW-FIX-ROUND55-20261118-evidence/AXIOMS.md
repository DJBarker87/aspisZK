# Round 55 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisJoinSatisfier55.lean | shared_unique55 | propext | 0 |
| AspisJoinSatisfier55.lean | shared_inj55 | propext | 0 |
| AspisJoinSatisfier55.lean | join_satisfier55 | propext, Classical.choice, Quot.sound | 3 |
| AspisJoinSatisfier55.lean | credit_obstruction55 | propext | 3 |
| AspisJoinSatisfier55.lean | credit_ne55 | propext, Quot.sound | 0 |
| AspisLampClass55.lean | lamp_receipts55 | propext, Classical.choice, Quot.sound | 3 |
| AspisLampClass55.lean | lamp_class55 | propext, Classical.choice, Quot.sound | 72 |
| AspisWorldAgreement55.lean | vec_eq_of_val55 | propext, Classical.choice, Quot.sound | 0 |
| AspisWorldAgreement55.lean | vault_amount_sameOD55 | propext, Classical.choice, Quot.sound | 1 |
| AspisWorldAgreement55.lean | world_agreement55 | propext, Classical.choice, Quot.sound | 3 |
| AspisWorldAgreement55.lean | lamp_only_of_agreement55 | propext | 1 |
| AspisHistoryThread55.lean | lamp_only_preimage55 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistoryThread55.lean | thread_history55 | propext, Classical.choice, Quot.sound | 72 |
| AspisHistoryTop55.lean | history55 | propext, Classical.choice, Quot.sound | 72 |
| AspisCrossObstruction55.lean | head_owner_ne55 | propext, Classical.choice, Quot.sound | 0 |
| AspisCrossObstruction55.lean | token_image_head_ne55 | propext, Classical.choice, Quot.sound | 1 |
| AspisCrossObstruction55.lean | source_destination_obstruction55 | propext, Classical.choice, Quot.sound | 3 |
