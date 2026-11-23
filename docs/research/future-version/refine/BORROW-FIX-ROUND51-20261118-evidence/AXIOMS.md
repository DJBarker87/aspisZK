# Round 51 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisInitialShape51.lean | fromLEBytes_zero51 | propext, Classical.choice, Quot.sound | 0 |
| AspisInitialShape51.lean | coption_u64_none_tag51 | propext, Classical.choice, Quot.sound | 0 |
| AspisInitialShape51.lean | initial_shape51 | propext, Classical.choice, Quot.sound | 3 |
| AspisInitialShape51.lean | shape_of_custody51 | propext, Classical.choice, Quot.sound | 1 |
| AspisInitialShape51.lean | shape_of_inv51 | propext, Classical.choice, Quot.sound | 3 |
| AspisTxClass51.lean | tree51 | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass51.lean | token_step51 | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass51.lean | class_facts51 | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass51.lean | sequence_solvency51 | propext, Classical.choice, Quot.sound | 72 |
| AspisToggleImage51.lean | replaceState_set51 | propext, Quot.sound | 0 |
| AspisToggleImage51.lean | withState_amount51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | withState_packed51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | withState_config51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | withState_live51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | withState_frozen51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | withState_notFrozen51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | decode_freeze51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | decode_thaw51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | metaKey_toggle51 | propext, Classical.choice, Quot.sound | 1 |
| AspisToggleImage51.lean | head_toggle51 | propext, Classical.choice, Quot.sound | 1 |
| AspisTokenWitness51.lean | token_one_class51 | propext, Classical.choice, Quot.sound | 72 |
| AspisTokenKinds51.lean | freeze_class51 | propext, Classical.choice, Quot.sound | 72 |
| AspisTokenKinds51.lean | thaw_class51 | propext, Classical.choice, Quot.sound | 72 |
| AspisTokenKinds51.lean | transfer_in_class51 | propext, Classical.choice, Quot.sound | 72 |
| AspisInitialState51.lean | initial_state_one51 | propext, Classical.choice, Quot.sound | 3 |
| AspisInitialState51.lean | initial_nonNative51 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistory51.lean | ord_stateIn51 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistory51.lean | ord_fee51 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistory51.lean | refused_while_frozen51 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistory51.lean | history_freeze_thaw51 | propext, Classical.choice, Quot.sound | 72 |
| AspisClassWitnesses51.lean | failed_class51 | propext, Classical.choice, Quot.sound | 72 |
| AspisClassWitnesses51.lean | foreign_class51 | propext, Classical.choice, Quot.sound | 72 |
| AspisKindWitness51.lean | entry_notFrozen51 | propext, Classical.choice, Quot.sound | 3 |
| AspisKindWitness51.lean | owned_shape51 | propext, Classical.choice, Quot.sound | 5 |
| AspisKindWitness51.lean | tx_class51_genesisOwned | propext, Classical.choice, Quot.sound | 72 |
