# Round 33 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `AspisContracts.SdkInstructionBuilders.systemMetas33` (contracts/SdkInstructionBuilders_systemMetas33.lean) | propext, Quot.sound | 5 (the four builders and the pubkey type) |
| `AspisContracts.SdkInstructionBuilders.systemMetasExist33` (contracts/SdkInstructionBuilders_systemMetasExist33.lean) | propext, Quot.sound | 5 |
| `systemBuilderBound_of_contract33`, `contract_of_systemBuilderBound33` (AspisRolloverBuilders33.lean) | propext, Quot.sound | 5 |
| `source_lists_satisfy_contract33` | propext | 1 |
| `antecedent30_of33` | propext, Classical.choice, Quot.sound | 55 |
| `row33_of_row31`, `readback_of33` (AspisRolloverCopyRow33.lean) | same three | 31, 43 |
| `allargs_row_not_from_occurrence33` | same three | 3 |
| `antecedent33_of31`, `antecedent30_of33'` | same three | 55 |
| `deposit_layer1_33`, `deposit_layer2_plug33` (AspisRolloverStatement33.lean) | same three | 55 |
| `rollover_whole33` (AspisRolloverWhole33.lean) | same three | 55 |
| `last_copy_row_witness33` (AspisRolloverJointWitness33.lean) | same three | 31 |
| `rollover_joint_witness33` | same three | 55 |

Every constant outside the three logical axioms is a name declared in the pinned AspisX2 TypesExternal / FunsExternal files (the 55 names of rounds 28 to 32, none new). No sorryAx, no ofReduceBool, no axiom declared by a non-emission module, no `native_decide`, no declaration using `sorry` in any final log.
