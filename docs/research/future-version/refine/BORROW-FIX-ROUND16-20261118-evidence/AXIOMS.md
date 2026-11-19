# Round 16 axiom audit

Every new theorem has a literal output in COMPILES.json. The final exact-source closures use only the three standard logical axioms and the 52 pinned emitted declarations mapped below. No additional declaration occurs. The closure includes dormant runtime branches; it is not a reached-call census.

## AspisDepositLayer1Statement16.lean

```text
'AspisRefine.BorrowFix16.deposit_layer1_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

'AspisRefine.BorrowFix16.statement10_false16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

## AspisDepositLayer2Plug16.lean

```text
'AspisRefine.BorrowFix16Plug.deposit_layer2_plug16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

## AspisDepositWitnessCounter16.lean

```text
'AspisRefine.BorrowFix16.witness_antecedent16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

'AspisRefine.BorrowFix16Witness.round15_counterexample16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

The following individual row mapping and quotations are reused from the accepted round-15 audit.

## `Slice.Insts.CoreCmpPartialEqArray.eq`

Census line 109: “CoreArraySliceOps (HM-D)” (PM:3); “The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used;” (D:584); member lists R:31,43; P14:2–7. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `Slice.Insts.CoreCmpPartialEqArray.ne`

Census line 108: “CoreArraySliceOps (HM-D)” (PM:2); “The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used;” (D:584); member lists R:31,43; P14:2–7. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `account_write.invoke_copy_two_v1`

Census line 162: “RuntimeCpi + S2TrustedSdkBorrow” (PM:61); “then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error).” (R:130); “The post-state of a call is stated against that pre-state.” (R:132). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `account_write.invoke_copy_v1`

Census line 161: “RuntimeCpi + S2TrustedSdkBorrow” (PM:60); “then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error).” (R:130); “The post-state of a call is stated against that pre-state.” (R:132). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `account_write.invoke_signed_copy_owner_and_account_v1`

Census line 164: “RuntimeCpi + S2TrustedSdkBorrow” (PM:63); “then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error).” (R:130); “The post-state of a call is stated against that pre-state.” (R:132); five-boundary instance F2:77,481–485; accepted class PIN:239. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `account_write.invoke_signed_copy_two_v1`

Census line 165: “RuntimeCpi + S2TrustedSdkBorrow” (PM:64); “then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error).” (R:130); “The post-state of a call is stated against that pre-state.” (R:132). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `account_write.invoke_signed_copy_v1`

Census line 163: “RuntimeCpi + S2TrustedSdkBorrow” (PM:62); “then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error).” (R:130); “The post-state of a call is stated against that pre-state.” (R:132); five-boundary instance F2:77,481–485; accepted class PIN:239. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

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
## `processor.runtime_stack_height_v1`

Census line 167: “RuntimeStackHeight” (PM:66); “SBF realisation the sol_get_stack_height syscall (invocation depth)” (R:77). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_account_info.AccountInfo.Insts.CoreCloneClone.clone`

Census line 127: “S2TrustedSdkBorrow” (PM:22); “data-borrow and RefCell guard semantics.” (D:479); “AccountInfo::clone is an Rc clone sharing the borrow cells.” (R:107). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_account_info.AccountInfo.data_is_empty`

Census line 130: “S2TrustedSdkBorrow” (PM:25); “data-borrow and RefCell guard semantics.” (D:479); “AccountInfo::clone is an Rc clone sharing the borrow cells.” (R:107); “Contract: return the value, or abort the instruction.” (R:107). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_account_info.AccountInfo.data_len`

Census line 129: “S2TrustedSdkBorrow” (PM:24); “data-borrow and RefCell guard semantics.” (D:479); “AccountInfo::clone is an Rc clone sharing the borrow cells.” (R:107); “Contract: return the value, or abort the instruction.” (R:107). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_account_info.AccountInfo.impl.lamports`

Census line 128: “S2TrustedSdkBorrow” (PM:23); “data-borrow and RefCell guard semantics.” (D:479); “AccountInfo::clone is an Rc clone sharing the borrow cells.” (R:107); “Contract: return the value, or abort the instruction.” (R:107). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_account_info.AccountInfo.try_borrow_data`

Census line 131: “S2TrustedSdkBorrow” (PM:26); “data-borrow and RefCell guard semantics.” (D:479); “AccountInfo::clone is an Rc clone sharing the borrow cells.” (R:107). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT`

Census line 135: “SdkConstant” (PM:30); “Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.” (R:35). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_instruction.account_meta.AccountMeta.new`

Census line 133: “SdkInstructionBuilders” (PM:28); “new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.” (origin/future-version:docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_poolAccountMeta.lean:4); constructor equations :10–14. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_instruction.account_meta.AccountMeta.new_readonly`

Census line 134: “SdkInstructionBuilders” (PM:29); “new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.” (origin/future-version:docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_poolAccountMeta.lean:4); constructor equations :10–14. **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_program.program.invoke`

Census line 136: “RuntimeCpi” (PM:31); “Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state;” (R:103). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_program.program.invoke_signed`

Census line 137: “RuntimeCpi” (PM:32); “Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state;” (R:103). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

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

## `solana_pubkey.Pubkey.from_str_const`

Census line 140: “SdkConstant” (PM:36); “Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.” (R:35). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.new_from_array`

Census line 139: “SdkTypeModels (HM-A)” (PM:35); “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_pubkey.Pubkey.to_bytes`

Census line 144: “SdkTypeModels (HM-A)” (PM:40); “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_rent.Rent`

Census line 174: “RuntimeRent” (PM:75); “minimum_balance(n) = (((128 + n) * lamports_per_byte_year) as f64 * exemption_threshold) as u64 and is_exempt(b, n) = b >= minimum_balance(n)” (R:90); “the rent sysvar's parameters of the deployed cluster (lamports_per_byte_year, exemption_threshold) are carried by value in the manifest” (R:90). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_rent.Rent.Insts.Solana_sysvarSysvar.get`

Census line 159: “RuntimeRent” (PM:58); “minimum_balance(n) = (((128 + n) * lamports_per_byte_year) as f64 * exemption_threshold) as u64 and is_exempt(b, n) = b >= minimum_balance(n)” (R:90); “the rent sysvar's parameters of the deployed cluster (lamports_per_byte_year, exemption_threshold) are carried by value in the manifest” (R:90). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_rent.Rent.is_exempt`

Census line 146: “RuntimeRent” (PM:43); “minimum_balance(n) = (((128 + n) * lamports_per_byte_year) as f64 * exemption_threshold) as u64 and is_exempt(b, n) = b >= minimum_balance(n)” (R:90); “the rent sysvar's parameters of the deployed cluster (lamports_per_byte_year, exemption_threshold) are carried by value in the manifest” (R:90). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_rent.Rent.minimum_balance`

Census line 145: “RuntimeRent” (PM:42); “minimum_balance(n) = (((128 + n) * lamports_per_byte_year) as f64 * exemption_threshold) as u64 and is_exempt(b, n) = b >= minimum_balance(n)” (R:90); “the rent sysvar's parameters of the deployed cluster (lamports_per_byte_year, exemption_threshold) are carried by value in the manifest” (R:90). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_sdk_ids.bpf_loader.id`

Census line 147: “SdkConstant” (PM:44); “Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.” (R:35). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_sdk_ids.bpf_loader_upgradeable.id`

Census line 177: “SdkConstant” (PM:45); “Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.” (R:35). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_sdk_ids.loader_v4.id`

Census line 148: “SdkConstant” (PM:46); “Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.” (R:35). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_sdk_ids.native_loader.id`

Census line 149: “SdkConstant” (PM:47); “Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.” (R:35). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_sdk_ids.system_program.id`

Census line 150: “SdkConstant” (PM:48); “Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.” (R:35). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_system_interface.instruction.allocate`

Census line 156: “SdkInstructionBuilders” (PM:55); “contract: produce the stated instruction bytes and metas, or abort on allocation failure. "Pure data" withdrawn.” (R:111). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_system_interface.instruction.assign`

Census line 153: “SdkInstructionBuilders” (PM:52); “contract: produce the stated instruction bytes and metas, or abort on allocation failure. "Pure data" withdrawn.” (R:111). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_system_interface.instruction.create_account`

Census line 151: “SdkInstructionBuilders” (PM:50); “contract: produce the stated instruction bytes and metas, or abort on allocation failure. "Pure data" withdrawn.” (R:111). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**

## `solana_system_interface.instruction.transfer`

Census line 155: “SdkInstructionBuilders” (PM:54); “contract: produce the stated instruction bytes and metas, or abort on allocation failure. "Pure data" withdrawn.” (R:111). **INSTANCE OF ADOPTED CLASS (D:600; R:3)**


