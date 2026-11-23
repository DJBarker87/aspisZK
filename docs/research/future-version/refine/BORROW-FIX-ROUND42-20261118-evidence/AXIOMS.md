# Round 42 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisTxPreimage42.lean | `preprocess42` | propext, Classical.choice, Quot.sound | 4 |
| AspisTxPreimage42.lean | `txFacts42` | propext, Classical.choice, Quot.sound | 4 |
| AspisTxExisting42.lean | `poolCalls_witnessRoot42` | propext, Classical.choice, Quot.sound | 29 |
| AspisTxExisting42.lean | `tx_witness42_existing` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxFresh42.lean | `ids26_42` | propext, Classical.choice, Quot.sound | 55 |
| AspisTxGenesisOwned42.lean | `poolCalls_genesisRoot42` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxGenesisOwned42.lean | `tx_witness42_genesisOwned` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxGenesisSystem42.lean | `poolCalls_genesisSysRoot42` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxGenesisSystem42.lean | `tx_witness42_genesisSystem` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxRolloverSystem42.lean | `poolCalls_rolloverSysRoot42` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxRolloverSystem42.lean | `tx_witness42_rolloverSystem` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxRolloverOwned42.lean | `poolCalls_ownedRoot42` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxRolloverOwned42.lean | `tx_witness42_rolloverOwned` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxWithdraw42.lean | `poolCalls_withdrawRoot42` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxWithdraw42.lean | `withdraw_inhabitant42` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxWithdrawV1_42.lean | `tx_witness42_withdrawalV1` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxWithdrawV2_42.lean | `tx_witness42_withdrawalV2` | propext, Classical.choice, Quot.sound | 67 |
