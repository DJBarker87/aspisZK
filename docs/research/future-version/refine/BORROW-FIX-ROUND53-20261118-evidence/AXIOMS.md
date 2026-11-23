# Round 53 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisWithdrawBase53.lean | nm_canonical53 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawBase53.lean | marker_valid53 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawBase53.lean | prefix_consistent53 | propext, Classical.choice, Quot.sound | 25 |
| AspisWithdrawPage53.lean | page_boundary53 | propext, Classical.choice, Quot.sound | 24 |
| AspisWithdrawLoad53.lean | load_relative53 | propext, Classical.choice, Quot.sound | 24 |
| AspisWithdrawRelativePrefix53.lean | relative_prefix53 | propext, Classical.choice, Quot.sound | 55 |
| AspisWithdrawGeneral53.lean | withdrawal_result_validation53 | propext, Classical.choice, Quot.sound | 1 |
| AspisWithdrawValues53.lean | continuation_values53 | propext, Classical.choice, Quot.sound | 20 |
| AspisWithdrawObservations53.lean | Obs53 | propext, Classical.choice, Quot.sound | 33 |
| AspisWithdrawObsConsistent53.lean | obs_consistent53 | propext, Classical.choice, Quot.sound | 25 |
| AspisWithdrawComplete53.lean | complete_observed53 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawCoherentWitness53.lean | relative_coherent53 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawJointWitness53.lean | relative_whole_and_consistent53 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawV1Class53.lean | tx_class53_withdrawalV1 | propext, Classical.choice, Quot.sound | 72 |
| AspisLaneDigest53.lean | lane_digest_canonical53 | propext, Classical.choice, Quot.sound | 0 |
| AspisLaneDigest53.lean | lane_digest_byte0_53 | propext, Classical.choice, Quot.sound | 0 |
| AspisLaneDigest53.lean | lane_digest_byte7_53 | propext, Classical.choice, Quot.sound | 0 |
| AspisLaneDigest53.lean | lane_digest53 | propext, Classical.choice, Quot.sound | 0 |
| AspisLaneDigest53.lean | lane_routing53 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawClass53.lean | withdraw_weak53 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawClass53.lean | withdraw_shape53 | propext, Classical.choice, Quot.sound | 5 |
| AspisWithdrawClass53.lean | withdraw_class53 | propext, Classical.choice, Quot.sound | 72 |
| AspisWithdrawV1Class51_53.lean | tx_class53_withdrawalV1_51 | propext, Classical.choice, Quot.sound | 72 |
| AspisDepositClass53.lean | deposit_shape53 | propext, Classical.choice, Quot.sound | 5 |
| AspisDepositClass53.lean | tx_class53_existing | propext, Classical.choice, Quot.sound | 72 |
