# Round 38 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `select_ten38`, `prepare_create_inv38`, `write_genesis_create_inv38` (AspisGenesisSysStages38.lean) | propext, Classical.choice, Quot.sound | 17, 28, 8 |
| `stages38`, `shape38` (AspisGenesisSysShape38.lean) | same three | 55 |
| `depth38`, `shared38`, `vault38`, `transferChecked38`, `source_sites38`, `receipts38` (AspisGenesisSysClauses38.lean) | same three | 55 |
| `sys_package38` (AspisGenesisSysPhysical38.lean) | same three | 55 |
| `plan_of_source38`, `rootSuccess38`, `endpoints38`, `nested38` (AspisGenesisSysPhysClauses38.lean) | same three | 29, 55, 55, 55 |
| `sys_untouched38`, `unpassed38`, `tokenEffects38`, `scope38`, `frames38` (AspisGenesisSysFrames38.lean) | `sys_untouched38`: propext, Quot.sound; the others the same three | 3, 3, 55, 55, 55 |
| `readback_of38`, `sysmetas_of38`, `helper_run38`, `antecedentB38_of38` (AspisGenesisSysLink38.lean) | same three | 43, 26, 55, 55 |
| `deposit_layer1_38`, `deposit_layer2_plug38` (AspisGenesisSysStatement38.lean) | same three | 55 |
| `view38_at`, `settle38_eq`, `token_window38`, `raw8_injective38` (AspisGenesisSysTables38.lean) | `view38_at`, `raw8_injective38`: propext, Quot.sound; the others the same three | 3 |
| `load_relative38` (AspisGenesisSysLoad38.lean) | same three | 24 |
| `plan_relative38`, `settle_relative38` (AspisGenesisSysPlan38.lean) | same three | 28, 30 |
| `select_genesis_system38` (AspisGenesisSysSelect38.lean) | same three | 27 |
| `create_or_allocate38`, `prepare_genesis_system38`, `payer38` (AspisGenesisSysPrepare38.lean) | same three | 40, 44, 23 |
| `write_genesis_system38` (AspisGenesisSysWrite38.lean) | same three | 8 |
| `handler_genesis_system38` (AspisGenesisSysWorld38.lean) | same three | 41 |
| `sites38` (AspisGenesisSysSites38.lean) | same three | 38 |
| `sys_frame38`, `token_frame38`, `genesis_sys_cpi_frames38`, `genesis_sys_bodies38` (AspisGenesisSysAntecedent38.lean) | same three | 3 each |
| `sys_eq38`, `extras38` (AspisGenesisSysExtras38.lean) | same three | 10, 43 |
| `genesis_sys_antecedent38` (AspisGenesisSysSatisfier38.lean; also re-prints `entry_read28`) | same three | 55 (6 for `entry_read28`) |
| `borrow_assignments38`, `other_assignments38`, `obs_consistent38` (AspisGenesisSysConsistency38.lean) | same three | 4, 4, 23 |
| `genesis_sys_whole38` (AspisGenesisSysWhole38.lean) | same three | 55 |
| `helper_link_witness38`, `last_copy_row_witness38`, `genesis_system_witness38` (AspisGenesisSysJoint38.lean) | same three | 35, 31, 55 |

Every constant outside the three logical axioms is a name declared in the pinned AspisX2 TypesExternal / FunsExternal files (the 55 names of rounds 28 to 34, none new; the union over the final logs equals the round 34 set). No sorryAx, no ofReduceBool, no axiom declared by a non-emission module, no `native_decide`, no declaration using `sorry` in any final log.
