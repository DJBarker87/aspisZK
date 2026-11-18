# Per-target opaque dependencies

Each row is extracted from the statement audit at BFIX12-goals-05. The three standard logical axioms are omitted in this table; their literal outputs remain in COMPILES.json.

| Target | Every opaque non-standard constant |
|---|---|
| `PermutationGoal12` | none |
| `HashFieldsGoal12` | `core.slice.Slice.chunks`, `core.slice.iter.Chunks`, `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` |
| `NoteCommitmentGoal12` | `core.slice.Slice.chunks`, `core.slice.iter.Chunks`, `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` |
| `TreeParentGoal12` | none |
| `SingleOutputGoal12` | none |
| `DepositLaneGoal12` | none |
| `TreeAppendGoal12` | none |
| `LaneEncodingGoal12` | `Slice.Insts.CoreCmpPartialEqArray.ne` |
| `PrepareAppendGoal12` | none |
| `EmptyRootsGoal12` | none |
| `DigestEncodingGoal12` | none |
| `RootAppendBytesGoal12` | none |
| `MasterCodecGoal12` | `Slice.Insts.CoreCmpPartialEqArray.ne` |
| `EntryLaneCodecGoal12` | `Slice.Insts.CoreCmpPartialEqArray.ne` |
| `RequestCodecGoal12` | `Slice.Insts.CoreCmpPartialEqArray.ne` |
| `RootLocationGoal12` | none |
| `MintParserRowGoal12` | `solana_pubkey.Pubkey`, `solana_pubkey.Pubkey.new_from_array`, `solana_pubkey.Pubkey.to_bytes` |
| `TokenParserRowGoal12` | `solana_pubkey.Pubkey`, `solana_pubkey.Pubkey.new_from_array`, `solana_pubkey.Pubkey.to_bytes` |
| `PageCodecRowGoal12` | `Slice.Insts.CoreCmpPartialEqArray.ne`, `core.option.Option.unwrap_or_default`, `core.result.Result.and_then`, `core.result.Result.is_err`, `solana_pubkey.Pubkey`, `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq`, `solana_pubkey.Pubkey.new_from_array`, `solana_pubkey.Pubkey.to_bytes` |
