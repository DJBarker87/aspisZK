# Round 37 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). No new axiom, no `sorry`, no `native_decide`, no raised limit.

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `pd_seeds_equal37`, `v2_create_seeds37` (AspisV2Consistency37.lean) | propext, Classical.choice, Quot.sound | 0 |
| `request_accounts37`, `load_relative37` (AspisV2Load37.lean) | same three | 21 and 24 (the SDK and validator items of the request/account checks and of the load) |
| `token_plan37`, `relative_prefix37` (AspisV2Prefix37.lean) | same three | 30 and 55 |
| `tail_consistent_v2_37` | same three | 22 (the emitted item types mentioned by the finite tables) |
| `obs_consistent_v2_37` (AspisV2ObsConsistent37.lean) | same three | 25 |
| `verifier_invoke_v2_37`, `complete_observed_v2_37` (AspisV2Complete37.lean) | same three | 27 and 63 |
| `relative_coherent_v2_37`, `withdraw_v2_witness35` (AspisV2Witness37.lean) | same three | 63 each |

Every mapped declaration is a constant printed by `#print axioms` that is not one of the three logical axioms; COMPILES.json lists the full output. The joint theorems print `solana_sdk_ids.bpf_loader_upgradeable.id` and `core.option.Option.as_ref`, used only as observations at the tuple's own arguments.
