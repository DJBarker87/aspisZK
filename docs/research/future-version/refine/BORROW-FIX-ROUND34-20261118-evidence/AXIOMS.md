# Round 34 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `select_eleven34`, `prepare_zeroed_inv34`, `write_zeroed_inv34`, `stages34` (AspisRolloverOwnedStages34.lean) | propext, Classical.choice, Quot.sound | 17, 21, 8, 55 |
| `shape34`, `depth34`, `shared34`, `vault34`, `transferChecked34`, `source_sites34`, `receipts34` (AspisRolloverOwnedShape34.lean) | same three | 55 |
| `deposit_layer1_34`, `deposit_layer2_plug34` (AspisRolloverOwnedStatement34.lean) | same three | 55 |
| `accounts34_ne3`, `view34_at`, `settle34_eq`, `token_window34` (AspisRolloverOwnedTables34.lean) | same three | 3 |
| `raw8_injective34` | propext, Quot.sound | 3 |
| `load_relative34` (AspisRolloverOwnedLoad34.lean) | same three | 24 |
| `unique_eleven30` (re-printed), `plan_relative34`, `settle_relative34` (AspisRolloverOwnedPlan34.lean) | same three | 6, 28, 30 |
| `select_rollover34` (AspisRolloverOwnedSelect34.lean) | same three | 27 |
| `payer34`, `prepare_rollover34` (AspisRolloverOwnedPrepare34.lean) | same three | 23, 37 |
| `write_rollover34` (AspisRolloverOwnedWrite34.lean) | same three | 8 |
| `borrow_assignments34`, `other_assignments34`, `obs_consistent34` (AspisRolloverOwnedWorld34.lean) | same three | 4, 4, 23 |
| `sites34`, `token_frame34`, `owned_cpi_frames34` (AspisRolloverOwnedSites34.lean) | same three | 38, 3, 3 |
| `zero_image_len34`, `zero_image_zero34`, `owned_antecedent34` (AspisRolloverOwnedAntecedent34.lean) | same three | 0, 0, 55 |
| `handler_rollover34`, `rollover_owned_witness34` (AspisRolloverOwnedWhole34.lean) | same three | 41, 55 |

Every constant outside the three logical axioms is a name declared in the pinned AspisX2 TypesExternal / FunsExternal files (the 55 names of rounds 28 to 33, none new). No sorryAx, no ofReduceBool, no axiom declared by a non-emission module, no `native_decide`, no declaration using `sorry` in any final log.
