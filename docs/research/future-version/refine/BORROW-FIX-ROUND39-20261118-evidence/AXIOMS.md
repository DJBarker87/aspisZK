# Round 39 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `amounts_lamports39`, `helperInstrs_len39` (AspisPrefundedHelper39.lean) | propext, Classical.choice, Quot.sound | 10, 15 |
| `helperLink_prefix_false38`, `genesis_prefunded_unsat38` (AspisPrefundedGenesis39.lean) | same three | 18, 55 |
| `helperLink_prefix_false31`, `rollover_prefunded_unsat33` (AspisPrefundedRollover39.lean) | same three | 18, 55 |
| `sat_val39` (AspisGenesisSysPrepare39.lean) | propext, Quot.sound | 0 |
| `deficit_ne39`, `deficit_zero39` (Prepare39) | same three | 0, 0 |
| `amounts39`, `create_or_allocate39t`, `create_or_allocate39a`, `prepare_genesis_system39t`, `prepare_genesis_system39a` (Prepare39) | same three | 27, 40, 40, 44, 44 |
| `chain_of_steps39`, `keys_of_steps39` (AspisGenesisSysWorld39.lean) | propext, Quot.sound | 10, 8 |
| `legFacts_of_steps39` (World39) | same three | 10 |
| `sites39` (AspisGenesisSysSites39.lean) | same three | 38 |
| `token_frame39`, `genesis_cpi_frames39`, `genesis_bodies39` (AspisGenesisSysAntecedent39.lean) | same three | 3, 10, 10 |

No `sorryAx`, no `Lean.ofReduceBool`, no axiom declared by a lane module.
