# Round 47 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on
the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal
and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no
`Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisTagTwelve47.lean | `head12_of_transferChecked47` | propext, Classical.choice, Quot.sound | 1 |
| AspisTagTwelve47.lean | `receipts_tag12_47` | propext, Classical.choice, Quot.sound | 67 |
| AspisKeepTree47.lean | `tree47` | propext, Classical.choice, Quot.sound | 5 |
| AspisKeepTree47.lean | `keep47` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxClass47.lean | `class_facts47` | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass47.lean | `sequence_solvency47` | propext, Classical.choice, Quot.sound | 72 |
| AspisWithdrawGeneral47.lean | `late_encode_gen47` | propext, Classical.choice, Quot.sound | 1 |
| AspisWithdrawGeneral47.lean | `withdrawal_result_validation47` | propext, Classical.choice, Quot.sound | 1 |
| AspisWithdrawLayout47.lean | `locations_two_three47` | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawLayout47.lean | `layout_from_page47` | propext, Classical.choice, Quot.sound | 26 |
| AspisSysShape47.lean | `sys_shape47` | propext, Classical.choice, Quot.sound | 5 |
| AspisGenesisSysClass47.lean | `tx_class47_genesisSystem` | propext, Classical.choice, Quot.sound | 72 |
| AspisRolloverSysClass47.lean | `tx_class47_rolloverSystem` | propext, Classical.choice, Quot.sound | 72 |
| AspisWithdrawTwo47.lean | `checked_two_three47` | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawTwo47.lean | `withdrawal_result_validation_two47` | propext, Classical.choice, Quot.sound | 1 |
