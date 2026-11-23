# Round 43 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on
the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal
and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no
`Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisFailedRow43.lean | `failed_vault_data43` | propext | 3 |
| AspisFailedRow43.lean | `fee_rollback_row43` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxClass43.lean | `frames_foreign43` | propext | 3 |
| AspisTxClass43.lean | `class_physical43` | propext, Classical.choice, Quot.sound | 67 |
| AspisSequence43.lean | `sequence_solvency43` | propext, Classical.choice, Quot.sound | 67 |
| AspisThreading43.lean | `failed_class_witness43` | propext, Classical.choice, Quot.sound | 67 |
| AspisThreading43.lean | `fee_differs43` | propext, Classical.choice, Quot.sound | 3 |
| AspisThreading43.lean | `foreign_class_witness43` | propext, Classical.choice, Quot.sound | 67 |
| AspisThreading43.lean | `thread_obligation43` | propext, Classical.choice, Quot.sound | 3 |
