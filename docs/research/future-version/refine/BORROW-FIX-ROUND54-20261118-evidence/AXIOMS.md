# Round 54 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal and FunsExternal files. No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisDepositPage54.lean | select_relative54 | propext, Classical.choice, Quot.sound | 27 |
| AspisDepositPage54.lean | page_splices54 | propext, Classical.choice, Quot.sound | 0 |
| AspisDepositPost54.lean | post_images54 | propext, Classical.choice, Quot.sound | 29 |
| AspisWithdrawLoad54.lean | load_relative54w | propext, Classical.choice, Quot.sound | 24 |
| AspisWithdrawRelativePrefix54.lean | relative_prefix54w | propext, Classical.choice, Quot.sound | 55 |
| AspisWithdrawCoherentWitness54.lean | relative_coherent54w | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawJointWitness54.lean | relative_whole_and_consistent54w | propext, Classical.choice, Quot.sound | 63 |
| AspisWithdrawV1Class54.lean | tx_class54_withdrawalV1 | propext, Classical.choice, Quot.sound | 72 |
| AspisWorldAgreement54.lean | world_agreement54 | propext, Classical.choice, Quot.sound | 3 |
| AspisWorldAgreement54.lean | info_ext54 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistoryThread54.lean | preimage_rollback54 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistoryThread54.lean | thread_history54 | propext, Classical.choice, Quot.sound | 72 |
| AspisDepositLoad54.lean | first_tree_valid54 | propext, Classical.choice, Quot.sound | 0 |
| AspisDepositLoad54.lean | deposit_next54 | propext, Classical.choice, Quot.sound | 0 |
| AspisDepositLoad54.lean | load_relative54 | propext, Classical.choice, Quot.sound | 24 |
| AspisDepositWhole54.lean | whole_relative54 | propext, Classical.choice, Quot.sound | 52 |
| AspisDepositWitness54.lean | relative_whole_and_consistent54 | propext, Classical.choice, Quot.sound | 52 |
| AspisDepositClass54.lean | tx_class54_existing | propext, Classical.choice, Quot.sound | 72 |
| AspisHistoryParts54.lean | receipts_dep54 | propext, Classical.choice, Quot.sound | 29 |
| AspisHistoryParts54.lean | receipts_wd54 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistoryParts54.lean | contribution_dep54 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistoryParts54.lean | contribution_wd54 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistoryParts54.lean | vault_amount_put54 | propext, Classical.choice, Quot.sound | 1 |
| AspisHistory54.lean | depOnly_four54 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistory54.lean | depOnly_five54 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistory54.lean | depOnly_other54 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistory54.lean | wdOnly_at54 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistory54.lean | wdOnly_other54 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistory54.lean | infocopy_eq54 | propext, Classical.choice, Quot.sound | 3 |
| AspisHistoryTop54.lean | history54 | propext, Classical.choice, Quot.sound | 72 |
