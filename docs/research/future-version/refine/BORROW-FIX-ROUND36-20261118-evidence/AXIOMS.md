# Round 36 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). No new axiom, no `sorry`, no `native_decide`, no raised limit.

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `policy_v2_encode36`, `master_v2_valid36`, `master_v2_encode36` (AspisV2Master36.lean) | propext, Classical.choice, Quot.sound | 0 |
| `policy_v2_decode36`, `master_v2_decode36`, `master_codec_v2_36` | same three | 1 (`Slice.Insts.CoreCmpPartialEqArray.ne`, adopted row `poolSliceArrayNe`) |
| `two_loader_verifier36`, `two_loader_token36`, `two_loader_other36` (AspisV2Accounts36.lean) | propext | 3 (the emitted account, key and cell types) |
| `two_loader_metadata36` | same three | 3 (the same types) |
| `matches_v2_36` (AspisV2Dispatch36.lean) | same three | 0 |
| `matches_owner_v2_36` | same three | 2 (`Pubkey` and `Pubkey.to_bytes`) |
| `obs_registry_auth_v2_36`, `authenticate_v1_v2_36`, `verifier_program_v2_36`, `dispatch_v2_36` | same three | 26, 17, 24 and 28 (the SDK items of the V2 authentication and of the dispatch planner) |
