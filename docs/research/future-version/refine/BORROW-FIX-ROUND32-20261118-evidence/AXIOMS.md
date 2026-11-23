# Round 32 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `helper_writable32`, `helperInstrs_unique32` (AspisRolloverBuilders32.lean) | propext, Classical.choice, Quot.sound | 15 |
| `contracts_leave_existence_open32`, `contracts_leave_bound_open32` | same three | 1 |
| `bound_of_accounts32` | propext, Quot.sound | 5 (the four builders and the pubkey type) |
| `antecedent30_of32` | same three | 55 (the same set as rounds 28 to 31) |
| `deposit_layer1_32`, `deposit_layer2_plug32` (AspisRolloverStatement32.lean) | same three | 55 |
| `sys_cases32`, `last_copy_row_of_env32` (AspisRolloverJoint32.lean) | propext (and the same three) | 3, 4 |
| `rollover_joint_witness32` (AspisRolloverJointWitness32.lean) | same three | 55 |

Every constant outside the three logical axioms is a name declared in the pinned AspisX2 TypesExternal / FunsExternal files (the 55 names of rounds 28 to 31, none new). No sorryAx, no ofReduceBool, no axiom declared by a non-emission module, no `native_decide`, no declaration using `sorry` in any final log.
