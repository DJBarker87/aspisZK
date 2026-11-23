# Round 49 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| contracts/SPL_LEGACY_EXEC21_frozenRefuses49.lean | frozenRefuses49 | propext, Classical.choice, Quot.sound | 1 |
| contracts/SPL_LEGACY_EXEC21_freezeThawState49.lean | freezeThawState49 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault49.lean | nonNative_of_touch49 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault49.lean | no_debit_frozen49 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault49.lean | toggle_effect49 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault49.lean | thaw_amount49 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault49.lean | thaw_gap48_excluded49 | propext, Classical.choice, Quot.sound | 1 |
| AspisFrozenVault49.lean | frozen_gap_unrelated49 | propext, Classical.choice, Quot.sound | 1 |
| AspisWeakDeposit49.lean | weak_of_full16 | propext, Classical.choice, Quot.sound | 52 |
| AspisWeakDeposit49.lean | full_of_weak16 | propext, Classical.choice, Quot.sound | 52 |
| AspisWeakFresh49.lean | weak_of_full26 | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak29_49.lean | stages29w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak29_49.lean | shape29w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak29_49.lean | full_of_weak29 | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak34_49.lean | stages34w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak34_49.lean | shape34w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak34_49.lean | full_of_weak34 | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak24_49.lean | source24w | propext, Classical.choice, Quot.sound | 63 |
| AspisWeak24_49.lean | source_values24w | propext, Classical.choice, Quot.sound | 63 |
| AspisWeak24_49.lean | full_of_weak24 | propext, Classical.choice, Quot.sound | 63 |
| AspisWeakSysTree49.lean | exec_of_body26_49 | propext | 3 |
| AspisWeak40G_49.lean | antecedentB40_of40w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak40G_49.lean | sys_package40w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak40G_49.lean | full_of_weak40 | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak40R_49.lean | antecedentB40_of40w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak40R_49.lean | sys_package40w | propext, Classical.choice, Quot.sound | 55 |
| AspisWeak40R_49.lean | full_of_weak40 | propext, Classical.choice, Quot.sound | 55 |
| AspisTx49.lean | toTx41 | propext, Classical.choice, Quot.sound | 67 |
| AspisTx49.lean | toClass47 | propext, Classical.choice, Quot.sound | 72 |
| AspisTx49.lean | sequence_solvency49 | propext, Classical.choice, Quot.sound | 72 |
