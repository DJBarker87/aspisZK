# Round 31 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `AspisRefine.BorrowFix31.helper_shape31` (AspisRolloverHelper31.lean) | propext, Classical.choice, Quot.sound | 16 opaque externals of the pinned AspisX2 emission |
| `readback_of31` (AspisRolloverLink31.lean) | same three | 43 |
| `antecedent30_of31` (AspisRolloverPremises31.lean) | same three | 55 (the same set as rounds 28 to 30) |
| `deposit_layer1_31` (`Statement31`), `deposit_layer2_plug31` (AspisRolloverStatement31.lean) | same three | the same 55 |
| `readback_finding31` (AspisRolloverFinding31.lean) | same three | the same 55 |
| `helper_link_witness31`, `amounts31`, `copy_row_consequent31` (AspisRolloverWitness31.lean) | same three | 35, 27, 3 |
| `adopted_rows_leave_metas_open31` (AspisRolloverMetasGap31.lean) | same three | 1 |
| `sites31`, `rollover_antecedent31`, `sys_eq31` (AspisRolloverBad31.lean) | same three | 38, 55, 10 |

Every constant outside the three logical axioms is a name declared in the pinned AspisX2 TypesExternal / FunsExternal files (checked against the list used in rounds 28 to 30: 55 names, none new). No sorryAx, no ofReduceBool, no axiom declared by a non-emission module, no `native_decide`, no declaration using `sorry` in any final log.
