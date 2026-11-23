# Round 50 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| contracts/SPL_LEGACY_EXEC21_frozenOnlyThawClose50.lean | frozenOnlyThawClose50 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenCall50.lean | frozenNonNative_of_shape50 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenCall50.lean | frozen_amount50 | propext, Classical.choice, Quot.sound | 1 |
| AspisTokenEffects50.lean | tokenEffects50_of4 | propext, Classical.choice, Quot.sound | 3 |
| AspisTokenEffects50.lean | physical50_of | propext, Classical.choice, Quot.sound | 3 |
| AspisTokenEffects50.lean | contrib_nopool50 | propext, Classical.choice, Quot.sound | 1 |
| AspisTokenEffects50.lean | tree_accounting50 | propext, Classical.choice, Quot.sound | 3 |
| AspisTokenEffects50.lean | sequence_accounting50 | propext, Classical.choice, Quot.sound | 3 |
| AspisTokenEffects50.lean | layer2_sequence50 | propext, Classical.choice, Quot.sound | 3 |
| AspisTxClass50.lean | tree50 | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass50.lean | token_step50 | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass50.lean | committed_assembly50 | propext, Classical.choice, Quot.sound | 4 |
| AspisTxClass50.lean | class_facts50 | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass50.lean | sequence_solvency50 | propext, Classical.choice, Quot.sound | 72 |
