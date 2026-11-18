# Round 12 axiom and statement-dependency audit

The exact final per-declaration outputs are in COMPILES.json. The trivial `goal_statement_audit12` mentions every target; it proves no target. The tables below give every non-standard opaque constant in those outputs, including emitted type carriers. Defined emitted field, tree, lane, master, error and leaf types are visible in AspisDepositClosedGoals12.lean. Standard logical axioms are propext, Classical.choice and Quot.sound.

The following adopted-row quotations are reused from the round-11 audit. A name in a conservative axiom closure can come from a contract premise or a dormant source branch. It does not establish that the call is reached.

## `Slice.Insts.CoreCmpPartialEqArray.eq`

Census line 109: “CoreArraySliceOps (HM-D)” (PM:3); “The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used;” (D:584); member lists R:31,43; P14:2–7. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `Slice.Insts.CoreCmpPartialEqArray.ne`

Census line 108: “CoreArraySliceOps (HM-D)” (PM:2); “The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used;” (D:584); member lists R:31,43; P14:2–7. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `account_write.write_account_data_v1`

Census line 160: “AccountWriteBoundary” (PM:59); “after the call, the account's data equals the old data with the stated bytes at the stated offset (or the stated fill), or its lamports equal the stated value; every other field of that account and every other account are unchanged; a failed borrow is an error return with nothing changed.” (R:9); listed instantiation R:54. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `alloc.rc.Rc`

Census line 173: “S2TrustedSdkBorrow” (PM:72); “each non-duplicate AccountInfo has its own freshly created Rc<RefCell<..>> for lamports and data, with no borrow outstanding;” (R:141); “a duplicate entry (dup marker) is an Rc clone of the earlier AccountInfo, so it shares both cells.” (R:142). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.cell.Ref`

Census line 169: “S2TrustedSdkBorrow” (PM:68); “each non-duplicate AccountInfo has its own freshly created Rc<RefCell<..>> for lamports and data, with no borrow outstanding;” (R:141); “a duplicate entry (dup marker) is an Rc clone of the earlier AccountInfo, so it shares both cells.” (R:142). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.cell.Ref.Insts.CoreOpsDerefDeref.deref`

Census line 115: “S2TrustedSdkBorrow” (PM:9); “data-borrow and RefCell guard semantics.” (D:479); “AccountInfo::clone is an Rc clone sharing the borrow cells.” (R:107). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.cell.RefCell`

Census line 168: “S2TrustedSdkBorrow” (PM:67); “each non-duplicate AccountInfo has its own freshly created Rc<RefCell<..>> for lamports and data, with no borrow outstanding;” (R:141); “a duplicate entry (dup marker) is an Rc clone of the earlier AccountInfo, so it shares both cells.” (R:142). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.option.Option.unwrap_or_default`

Census line 117: “CoreOptionResultCombinators (HM-C)” (PM:11); “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583); member lists R:43; P14:8–16; corrected HM-C label PM/VM and changelog. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.result.Result.and_then`

Census line 122: “CoreOptionResultCombinators (HM-C)” (PM:16); “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583); member lists R:43; P14:8–16; corrected HM-C label PM/VM and changelog. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.result.Result.is_err`

Census line 120: “CoreOptionResultCombinators (HM-C)” (PM:14); “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583); member lists R:43; P14:8–16; corrected HM-C label PM/VM and changelog. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.result.Result.is_ok_and`

Census line 119: “CoreOptionResultCombinators (HM-C)” (PM:13); “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583); member lists R:43; P14:8–16; corrected HM-C label PM/VM and changelog. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.result.Result.ok`

Census line 121: “CoreOptionResultCombinators (HM-C)” (PM:15); “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583); member lists R:43; P14:8–16; corrected HM-C label PM/VM and changelog. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.slice.Slice.chunks`

Census line 123: “CoreSliceIteratorModel (HM-B)” (PM:18); “behave as the pinned Rust core library” (D:579); Chunks member R:64; nonzero-size clause R:108; carrier is explicit iterator state. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.slice.iter.Chunks`

Census line 171: “CoreSliceIteratorModel (HM-B)” (PM:70); “behave as the pinned Rust core library” (D:579); Chunks member R:64; nonzero-size clause R:108; carrier is explicit iterator state. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next`

The census missed this multiline `axiom` declaration: installed AspisX2/FunsExternal.lean:171–176, SHA256 633b0c94ba4a5b7439c2187086a835767dc90170d241ac9fb8119fe58df627ed. Its census discussion at line 210 cites P14:17 but incorrectly treats it as absent. P14:17 quotes “CoreSliceIteratorModel (HM-B) new member: slice Chunks”, used by “poseidon2::hash_fields (statement crate)”. R:64 records three members in the class; the adopted class says “behave as the pinned Rust core library” (D:579). The successful U8 chunks/next projection is explicitly included in poolChunks10. This is a census omission, not a missing behaviour row or an additional axiom introduced by this lane.

## `solana_account_info.AccountInfo.try_borrow_data`

Census line 131: “S2TrustedSdkBorrow” (PM:26); “data-borrow and RefCell guard semantics.” (D:479); “AccountInfo::clone is an Rc clone sharing the borrow cells.” (R:107). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_instruction.account_meta.AccountMeta.new`

Census line 133: “SdkInstructionBuilders” (PM:28); “new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.” (origin/future-version:docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_poolAccountMeta.lean:4); constructor equations :10–14. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_instruction.account_meta.AccountMeta.new_readonly`

Census line 134: “SdkInstructionBuilders” (PM:29); “new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.” (origin/future-version:docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_poolAccountMeta.lean:4); constructor equations :10–14. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey`

Census line 179: “SdkTypeModels (HM-A)” (PM:73); “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq`

Census line 175: “SdkTypeModels (HM-A)” (PM:34); “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref`

Census line 176: “SdkTypeModels (HM-A)” (PM:41); “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.create_program_address`

Census line 143: “SdkAddressDerivation” (PM:39); “find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses” (R:69). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.find_program_address`

Census line 142: “SdkAddressDerivation” (PM:38); “find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses” (R:69). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.new_from_array`

Census line 139: “SdkTypeModels (HM-A)” (PM:35); “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.to_bytes`

Census line 144: “SdkTypeModels (HM-A)” (PM:40); “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

The field-word Chunks projection is `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12`. Pinned Rust core source references: `library/core/src/slice/mod.rs:1156` and `library/core/src/slice/iter.rs:1503`, as identified by the emission. The positive-size constructor and advancing next equations state iterator semantics, not hash success. The old U8 successful projection does not provide this field-word totality.
