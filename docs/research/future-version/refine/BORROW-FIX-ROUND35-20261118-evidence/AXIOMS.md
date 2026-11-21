# Round 35 axiom audit

Final compiled sources only (COMPILES.json has the printed output of every module). No new axiom, no `sorry`, no `native_decide`, no raised limit.

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `registry_v2_valid35` (AspisV2Codec35.lean) | propext, Classical.choice, Quot.sound | 0 |
| `registry_v2_decode35` (AspisV2Codec35.lean) | same three | 1 (`Slice.Insts.CoreCmpPartialEqArray.ne`, the slice-array comparison, adopted row `poolSliceArrayNe`) |
| `range_seg35` (AspisV2Seg35.lean) | same three | 0 |
| `entry_v2_valid35` (AspisV2Entry35.lean), `entry_v2_parts35` (AspisV2EntryParts35.lean) | same three | 0 |
| `entry_v2_decode35` (AspisV2EntryDecode35.lean) | same three | 1 (same comparison) |
| `policy_v2_flag35`, `policy_v2_valid35`, `policy_flag2_rejected35` (AspisV2Policy35.lean) | same three | 0 |
| `registry_auth_v2_35` (AspisV2Auth35.lean) | same three | 26 (the SDK items of the V2 authentication: Pubkey constructor, `to_bytes`, `create_program_address`, `try_borrow_data`, `Ref.deref`, `bpf_loader_upgradeable.id`, `Option.as_ref`, `Result.ok`, `Result.is_ok_and` and the slice comparisons) |
