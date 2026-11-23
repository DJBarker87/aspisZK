# Round 48 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the
listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and
FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| contracts/SPL_LEGACY_EXEC21_frozenRefuses48.lean | frozenRefuses48 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault48.lean | nonNative_of_touch48 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault48.lean | no_debit_frozen48 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault48.lean | tokenEffects4_excludes_frozen48 | propext, Classical.choice, Quot.sound | 3 |
| AspisFrozenVault48.lean | frozen_amount_gap48 | propext, Classical.choice, Quot.sound | 1 |
