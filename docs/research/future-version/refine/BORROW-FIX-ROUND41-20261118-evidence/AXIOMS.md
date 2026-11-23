# Round 41 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisAllKindsCalls41.lean | `poolCalls_eq41` | propext, Classical.choice, Quot.sound | 3 |
| AspisAllKinds41.lean | `layer2_all_kinds41` | propext, Classical.choice, Quot.sound | 67 |
| AspisAllKindsWitness41.lean | `kind_witnesses41` | propext, Classical.choice, Quot.sound | 67 |
