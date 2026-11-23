# Round 44 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). Every printed theorem depends only on
the listed logical axioms and, in the last column, on that many declarations from the pinned AspisX1/AspisX2 TypesExternal
and FunsExternal files (the trust boundary of the emission; each has a row in the maps of record). No `sorryAx`, no
`Lean.ofReduceBool`, no axiom declared by a lane module.

| Module | Theorem | Logical axioms | Pinned emitted declarations |
|---|---|---|---|
| AspisOwnerDerive44.lean | `owner_kept_foreign44` | propext, Classical.choice, Quot.sound | 1 |
| AspisOwnerDerive44.lean | `owner_kept_nonzero44` | propext, Classical.choice, Quot.sound | 1 |
| AspisOwnerDerive44.lean | `live_nonzero44` | propext, Classical.choice, Quot.sound | 1 |
| AspisOwnerDerive44.lean | `frames_owner44` | propext, Classical.choice, Quot.sound | 3 |
| AspisOwnerDerive44.lean | `endpoints_of_raw6` | propext | 3 |
| AspisTokenTree44.lean | `packed_width44` | propext, Classical.choice, Quot.sound | 1 |
| AspisTokenTree44.lean | `tree44` | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass44.lean | `inv_entry44` | propext, Classical.choice, Quot.sound | 4 |
| AspisTxClass44.lean | `inv_failed44` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxClass44.lean | `thread_roots44` | propext, Quot.sound | 3 |
| AspisTxClass44.lean | `foreign_step44` | propext, Classical.choice, Quot.sound | 3 |
| AspisTxClass44.lean | `token_step44` | propext, Classical.choice, Quot.sound | 72 |
| AspisTxClass44.lean | `committed_assembly44` | propext, Classical.choice, Quot.sound | 4 |
| AspisTxClass44.lean | `class_facts44` | propext, Classical.choice, Quot.sound | 72 |
| AspisSequence44.lean | `sequence_solvency44` | propext, Classical.choice, Quot.sound | 72 |
| AspisWitnessLemmas44.lean | `littleEndian_lt44` | propext, Classical.choice, Quot.sound | 0 |
| AspisWitnessLemmas44.lean | `amount_lt44` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas44.lean | `config_length44` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas44.lean | `packed_refl44` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitnessLemmas44.lean | `decode_ixUi44` | propext, Classical.choice, Quot.sound | 1 |
| AspisWitness44.lean | `token_class_witness44` | propext, Classical.choice, Quot.sound | 72 |
| AspisWitness44.lean | `history_witness44` | propext, Classical.choice, Quot.sound | 72 |
