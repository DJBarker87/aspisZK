# Round 45 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on
the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal
and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no
`Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisKeepTree45.lean | `tree45` | propext, Classical.choice, Quot.sound | 5 |
| AspisKeepKinds45.lean | `receipts_transfer45` | propext, Classical.choice, Quot.sound | 67 |
| AspisKeep45.lean | `keep45` | propext, Classical.choice, Quot.sound | 67 |
| AspisTxClass45.lean | `class_facts45` | propext, Classical.choice, Quot.sound | 72 |
| AspisSequence45.lean | `sequence_solvency45` | propext, Classical.choice, Quot.sound | 72 |
| AspisWitnessLemmas45.lean | `replace_len45` | propext | 0 |
| AspisWitnessLemmas45.lean | `withAmount_bytes45` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas45.lean | `replace_amount45` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas45.lean | `replace_packed45` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas45.lean | `replace_config45` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas45.lean | `replace_state45` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas45.lean | `replace_live45` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas45.lean | `le_amount45` | propext, Classical.choice, Quot.sound | 0 |
| AspisWitness45.lean | `token_in_class45` | propext, Classical.choice, Quot.sound | 72 |
| AspisWitness45.lean | `history_in_witness45` | propext, Classical.choice, Quot.sound | 72 |
| AspisDepositShape45.lean | `live_len45` | propext, Classical.choice, Quot.sound | 1 |
| AspisDepositShape45.lean | `splice_owner_row45` | propext, Classical.choice, Quot.sound | 3 |
| AspisDepositShape45.lean | `deposit_shape45` | propext, Classical.choice, Quot.sound | 5 |
| AspisDepositPack45.lean | `token_image_swap45` | propext, Classical.choice, Quot.sound | 1 |
| AspisDepositPack45.lean | `cpi_pack45` | propext, Classical.choice, Quot.sound | 3 |
| AspisDepositClass45.lean | `tx_class45_existing` | propext, Classical.choice, Quot.sound | 72 |
| AspisDepositHistory45.lean | `history_deposit_witness45` | propext, Classical.choice, Quot.sound | 72 |
