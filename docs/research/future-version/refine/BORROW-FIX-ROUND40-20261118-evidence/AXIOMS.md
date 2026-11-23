# Round 40 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisCanonDecomp40.lean | `body_unique40` | propext | 3 |
| AspisCanonDecomp40.lean | `canonical_of_shape40` | propext, Quot.sound | 10 |
| AspisCanonDecomp40.lean | `notSystem_call40` | propext | 3 |
| AspisGenesisSysShape40.lean | `stages40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysShape40.lean | `shape40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysClauses40.lean | `depth40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysClauses40.lean | `shared40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysClauses40.lean | `vault40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysClauses40.lean | `transferChecked40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysClauses40.lean | `source_sites40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysClauses40.lean | `receipts40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysPhysical40.lean | `sys_package40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysPhysClauses40.lean | `plan_of_source40` | propext, Classical.choice, Quot.sound | 29 |
| AspisGenesisSysPhysClauses40.lean | `rootSuccess40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysPhysClauses40.lean | `endpoints40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysPhysClauses40.lean | `nested40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysFrames40.lean | `sys_untouched40` | propext, Quot.sound | 3 |
| AspisGenesisSysFrames40.lean | `unpassed40` | propext, Classical.choice, Quot.sound | 3 |
| AspisGenesisSysFrames40.lean | `tokenEffects40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysFrames40.lean | `scope40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysFrames40.lean | `frames40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysLink40.lean | `readback_of40` | propext, Classical.choice, Quot.sound | 43 |
| AspisGenesisSysLink40.lean | `sysmetas_of40` | propext, Classical.choice, Quot.sound | 26 |
| AspisGenesisSysLink40.lean | `helper_run40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysLink40.lean | `antecedentB40_of40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysStatement40.lean | `deposit_layer1_40_genesis` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysStatement40.lean | `deposit_layer2_plug40_genesis` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverShape40.lean | `shape40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverShape40.lean | `stages40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverClauses40.lean | `depth40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverClauses40.lean | `shared40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverClauses40.lean | `vault40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverClauses40.lean | `transferChecked40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverClauses40.lean | `source_sites40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverClauses40.lean | `receipts40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverStatement40.lean | `deposit_layer1_40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverStatement40.lean | `deposit_layer2_plug40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverLink40.lean | `readback_of40` | propext, Classical.choice, Quot.sound | 43 |
| AspisRolloverLink40.lean | `sysmetas_of40` | propext, Classical.choice, Quot.sound | 26 |
| AspisRolloverLink40.lean | `antecedentB40_of40` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverLink40.lean | `deposit_layer1_40_rollover` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverLink40.lean | `deposit_layer2_plug40_rollover` | propext, Classical.choice, Quot.sound | 55 |
| AspisSysLeg40.lean | `stepsGood_T40` | propext, Classical.choice, Quot.sound | 8 |
| AspisSysLeg40.lean | `stepsGood_A40` | propext, Classical.choice, Quot.sound | 8 |
| AspisSysLeg40.lean | `finT_page40` | propext, Classical.choice, Quot.sound | 1 |
| AspisGenesisSysExtras40.lean | `canonical_root40` | propext, Classical.choice, Quot.sound | 10 |
| AspisGenesisSysExtras40.lean | `extras40` | propext, Classical.choice, Quot.sound | 43 |
| AspisGenesisSysSatisfier40.lean | `atoms_succeeded40` | propext | 3 |
| AspisGenesisSysSatisfier40.lean | `allSucceeded_root40` | propext, Classical.choice, Quot.sound | 10 |
| AspisGenesisSysSatisfier40.lean | `genesis_antecedent40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysConsistency40.lean | `obs_common40` | propext, Classical.choice, Quot.sound | 23 |
| AspisGenesisSysWhole40.lean | `genesis_whole40` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysLegs40.lean | `legfT40` | propext, Classical.choice, Quot.sound | 11 |
| AspisGenesisSysLegs40.lean | `legfA40` | propext, Classical.choice, Quot.sound | 11 |
| AspisGenesisSysJoint40T.lean | `helper_link_witness40t` | propext, Classical.choice, Quot.sound | 35 |
| AspisGenesisSysJoint40T.lean | `last_copy_row_witness40t` | propext, Classical.choice, Quot.sound | 31 |
| AspisGenesisSysWitness40T.lean | `genesis_system_witness40t` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysJoint40A.lean | `helper_link_witness40a` | propext, Classical.choice, Quot.sound | 35 |
| AspisGenesisSysJoint40A.lean | `last_copy_row_witness40a` | propext, Classical.choice, Quot.sound | 31 |
| AspisGenesisSysWitness40A.lean | `genesis_system_witness40a` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysCreate40.lean | `antecedent40_of38` | propext, Classical.choice, Quot.sound | 55 |
| AspisGenesisSysCreate40.lean | `genesis_system_witness40c` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverPrepare40.lean | `amounts40r` | propext, Classical.choice, Quot.sound | 27 |
| AspisRolloverPrepare40.lean | `create_or_allocate40rt` | propext, Classical.choice, Quot.sound | 40 |
| AspisRolloverPrepare40.lean | `create_or_allocate40ra` | propext, Classical.choice, Quot.sound | 40 |
| AspisRolloverPrepare40.lean | `prepare_rollover40rt` | propext, Classical.choice, Quot.sound | 44 |
| AspisRolloverPrepare40.lean | `prepare_rollover40ra` | propext, Classical.choice, Quot.sound | 44 |
| AspisRolloverWorld40.lean | `legFacts_of_steps40r` | propext, Classical.choice, Quot.sound | 10 |
| AspisRolloverSites40.lean | `sites40r` | propext, Classical.choice, Quot.sound | 38 |
| AspisRolloverAntecedent40.lean | `token_frame40r` | propext, Classical.choice, Quot.sound | 3 |
| AspisRolloverAntecedent40.lean | `rollover_cpi_frames40r` | propext, Classical.choice, Quot.sound | 10 |
| AspisRolloverAntecedent40.lean | `rollover_bodies40r` | propext, Classical.choice, Quot.sound | 10 |
| AspisRolloverExtras40.lean | `canonical_root40r` | propext, Classical.choice, Quot.sound | 10 |
| AspisRolloverExtras40.lean | `extras40r` | propext, Classical.choice, Quot.sound | 43 |
| AspisRolloverSatisfier40.lean | `atoms_succeeded40r` | propext | 3 |
| AspisRolloverSatisfier40.lean | `allSucceeded_root40r` | propext, Classical.choice, Quot.sound | 10 |
| AspisRolloverSatisfier40.lean | `rollover_antecedent40r` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverConsistency40.lean | `obs_common40r` | propext, Classical.choice, Quot.sound | 23 |
| AspisRolloverWhole40.lean | `rollover_whole40r` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverLegs40.lean | `legfT40r` | propext, Classical.choice, Quot.sound | 11 |
| AspisRolloverLegs40.lean | `legfA40r` | propext, Classical.choice, Quot.sound | 11 |
| AspisRolloverJoint40T.lean | `helper_link_witness40rt` | propext, Classical.choice, Quot.sound | 35 |
| AspisRolloverJoint40T.lean | `last_copy_row_witness40rt` | propext, Classical.choice, Quot.sound | 31 |
| AspisRolloverJoint40A.lean | `helper_link_witness40ra` | propext, Classical.choice, Quot.sound | 35 |
| AspisRolloverJoint40A.lean | `last_copy_row_witness40ra` | propext, Classical.choice, Quot.sound | 31 |
| AspisRolloverWitness40T.lean | `rollover_system_witness40rt` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverWitness40A.lean | `rollover_system_witness40ra` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverCreate40.lean | `antecedent40_of33` | propext, Classical.choice, Quot.sound | 55 |
| AspisRolloverCreate40.lean | `rollover_system_witness40rc` | propext, Classical.choice, Quot.sound | 55 |
| AspisSysBalance40.lean | `transfer_balance40` | propext, Classical.choice, Quot.sound | 0 |
| AspisSysBalance40.lean | `numeric_domains_satisfiable40` | propext, Classical.choice, Quot.sound | 0 |
