# Round 30 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `AspisRefine.BorrowFix30.rollover_whole_and_consistent30` (AspisRolloverWhole30.lean) | propext, Classical.choice, Quot.sound | 55 opaque externals of the pinned AspisX2 emission (the same set as rounds 28 and 29) |
| `deposit_layer1_30` (`Statement30`), `deposit_layer2_plug30` | same three | the same 55 |
| every other `#print axioms` line in the 31 modules | same three | subsets of the same list (counts in COMPILES.json) |

No sorryAx, no ofReduceBool, no axiom declared by a non-emission module, no `native_decide`, no declaration using `sorry` in any final log.
