# Round 52 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisWithdrawPageThree52.lean | page_parts52 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawPageThree52.lean | page_roots52 | propext, Classical.choice, Quot.sound | 3 |
| AspisWithdrawPageThree52.lean | page_header52 | propext, Classical.choice, Quot.sound | 7 |
| AspisWithdrawPageThree52.lean | page_read52 | propext, Classical.choice, Quot.sound | 1 |
| AspisWithdrawPageThree52.lean | page_image_decodes52 | propext, Classical.choice, Quot.sound | 7 |
| AspisWithdrawPageThree52.lean | page_append_three52 | propext, Classical.choice, Quot.sound | 1 |
| AspisWithdrawPage52.lean | page_boundary52 | propext, Classical.choice, Quot.sound | 24 |
| AspisWithdrawWrites52.lean | writes52 | propext, Classical.choice, Quot.sound | 8 |
| AspisWithdrawTailConsistency52.lean | tail_consistent52 | propext, Classical.choice, Quot.sound | 4 |
| AspisWithdrawObsConsistent52.lean | obs_consistent52 | propext, Classical.choice, Quot.sound | 25 |
| AspisWithdrawObservations52.lean | Obs52 | propext, Classical.choice, Quot.sound | 33 |
| AspisWithdrawVerify52.lean | verify_from_calls52 | propext, Classical.choice, Quot.sound | 25 |
| AspisWithdrawVerify52.lean | handler_from_stages52 | propext, Classical.choice, Quot.sound | 56 |
| AspisWithdrawLaneCounter52.lean | lane_counter52 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawLaneCounter52.lean | counter_split52 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawLaneCounter52.lean | lane_counter_image52 | propext, Classical.choice, Quot.sound | 0 |
| AspisWithdrawAntecedent52.lean | antecedent_from_source52 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawLoad52.lean | load_relative52 | propext, Classical.choice, Quot.sound | 24 |
| AspisWithdrawRelativePrefix52.lean | relative_prefix52 | propext, Classical.choice, Quot.sound | 55 |
| AspisWithdrawComplete52.lean | complete_observed52 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawValues52.lean | continuation_values52 | propext, Classical.choice, Quot.sound | 20 |
| AspisWithdrawCoherentWitness52.lean | relative_coherent52 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawJointWitness52.lean | relative_whole_and_consistent52 | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawKind52.lean | withdraw_class52 | propext, Classical.choice, Quot.sound | 72 |
| AspisWithdrawV1Class52.lean | tx_class52_withdrawalV1 | propext, Classical.choice, Quot.sound | 72 |
| AspisLaneRouting52.lean | lane_first_byte52 | propext, Classical.choice, Quot.sound | 0 |
| AspisLaneRouting52.lean | first_byte_zero52 | propext, Classical.choice, Quot.sound | 0 |
| AspisLaneRouting52.lean | output_lane_zero52 | propext, Classical.choice, Quot.sound | 0 |
| AspisLaneRouting52.lean | deposit_lane_cases52 | propext, Classical.choice, Quot.sound | 0 |
| AspisTwoLeafTree52.lean | two_leaf_tree52 | propext, Classical.choice, Quot.sound | 0 |
