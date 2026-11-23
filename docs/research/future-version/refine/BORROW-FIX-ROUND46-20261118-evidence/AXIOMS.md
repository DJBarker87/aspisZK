# Round 46 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on
the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal
and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no
`Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisTransferPacks46.lean | `transfer_tag46` | propext, Classical.choice, Quot.sound | 1 |
| AspisTransferPacks46.lean | `pack_tag12_of_rows46` | propext, Classical.choice, Quot.sound | 5 |
| AspisTransferPacks46.lean | `transferPacks45_of_rows46` | propext, Classical.choice, Quot.sound | 5 |
| AspisSharedLaneConflict46.lean | `lane_counter_two46` | propext, Classical.choice, Quot.sound | 0 |
| AspisSharedLaneConflict46.lean | `deposit_next_counter46` | propext, Classical.choice, Quot.sound | 0 |
| AspisSharedLaneConflict46.lean | `splice_lane46` | propext, Classical.choice, Quot.sound | 3 |
| AspisSharedLaneConflict46.lean | `shared_lane_conflict46` | propext, Classical.choice, Quot.sound | 14 |
| AspisOwnedShape46.lean | `copies_pack46` | propext, Classical.choice, Quot.sound | 3 |
| AspisOwnedShape46.lean | `owned_shape46` | propext, Classical.choice, Quot.sound | 5 |
| AspisGenesisClass46.lean | `tx_class46_genesisOwned` | propext, Classical.choice, Quot.sound | 72 |
| AspisRolloverClass46.lean | `rollover_views46` | propext | 3 |
| AspisRolloverClass46.lean | `tx_class46_rolloverOwned` | propext, Classical.choice, Quot.sound | 72 |
| AspisWithdrawClass46.lean | `swap_pack46` | propext, Classical.choice, Quot.sound | 1 |
| AspisWithdrawClass46.lean | `withdraw_shape46` | propext, Classical.choice, Quot.sound | 5 |
| AspisWithdrawKind46.lean | `withdraw_class46` | propext, Classical.choice, Quot.sound | 72 |
| AspisWithdrawV1Class46.lean | `tx_class46_withdrawalV1` | propext, Classical.choice, Quot.sound | 72 |
| AspisWithdrawV2Class46.lean | `tx_class46_withdrawalV2` | propext, Classical.choice, Quot.sound | 72 |
