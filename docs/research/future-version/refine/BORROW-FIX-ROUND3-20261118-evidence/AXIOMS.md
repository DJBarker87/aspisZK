# Executed final axioms audit

Exact per-theorem output is in COMPILES.json, final successful attempts. Failed attempts are diagnostics and give no theorem credit. Every non-logical name below is a pinned emitted external; rows are from `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv`, with the form-6 packaging map explicitly identified. Merely appearing under the processor expression does not supply a behaviour contract for that external. No such behaviour is inferred by these gate diagnostics.

| Printed constant | Trust row |
|---|---|
| `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` | AllocatorABICompilerSourceToELF + TrustedStd |
| `Classical.choice` | Lean logical axiom (accepted) |
| `Quot.sound` | Lean logical axiom (accepted) |
| `Shared0Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D) |
| `Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D) |
| `Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D) |
| `account_write.invoke_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow (copy boundary) |
| `account_write.invoke_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow (copy boundary) |
| `account_write.invoke_for_return_data_v1` | RuntimeCpi + RuntimeReturnData (form 6; x19-pkg/lead-name-map.tsv:13) |
| `account_write.invoke_signed_copy_owner_and_account_v1` | RuntimeCpi + S2TrustedSdkBorrow (copy boundary) |
| `account_write.invoke_signed_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow (copy boundary) |
| `account_write.invoke_signed_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow (copy boundary) |
| `account_write.write_account_data_v1` | AccountWriteBoundary |
| `alloc.rc.Rc` | S2TrustedSdkBorrow |
| `alloc.vec.Vec.into_boxed_slice` | AllocatorABICompilerSourceToELF + TrustedStd |
| `core.array.Array.each_ref` | CoreArraySliceOps (HM-D) |
| `core.array.Array.map` | CoreArraySliceOps (HM-D) |
| `core.bool.Bool.then_some` | CoreOptionResultCombinators (HM-C) |
| `core.cell.Ref` | S2TrustedSdkBorrow |
| `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | S2TrustedSdkBorrow |
| `core.cell.RefCell` | S2TrustedSdkBorrow |
| `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators (HM-C) |
| `core.option.Option.as_ref` | CoreOptionResultCombinators (HM-C) |
| `core.option.Option.unwrap_or_default` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.and_then` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.is_err` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.is_ok_and` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.ok` | CoreOptionResultCombinators (HM-C) |
| `core.slice.Slice.chunks` | CoreSliceIteratorModel (HM-B) |
| `core.slice.iter.Chunks` | CoreSliceIteratorModel (HM-B) |
| `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` | CoreSliceIteratorModel (HM-B) |
| `core.str.converts.from_utf8` | TrustedStd |
| `core.str.error.Utf8Error` | TrustedStd |
| `processor.runtime_stack_height_v1` | RuntimeStackHeight |
| `propext` | Lean logical axiom (accepted) |
| `solana_account_info.AccountInfo.Insts.CoreCloneClone.clone` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_is_empty` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_len` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.impl.lamports` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.try_borrow_data` | S2TrustedSdkBorrow |
| `solana_clock.Clock.Insts.Solana_sysvarSysvar.get` | RuntimeClockSlotBinding |
| `solana_hash.Hash` | SdkTypeModels (HM-A) |
| `solana_hash.Hash.to_bytes` | SdkTypeModels (HM-A) |
| `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT` | SdkConstant |
| `solana_instruction.account_meta.AccountMeta.new` | SdkInstructionBuilders |
| `solana_instruction.account_meta.AccountMeta.new_readonly` | SdkInstructionBuilders |
| `solana_program.program.invoke` | RuntimeCpi |
| `solana_program.program.invoke_signed` | RuntimeCpi |
| `solana_program.program.set_return_data` | RuntimeReturnData |
| `solana_pubkey.Pubkey` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.create_program_address` | SdkAddressDerivation |
| `solana_pubkey.Pubkey.create_with_seed` | SdkAddressDerivation |
| `solana_pubkey.Pubkey.find_program_address` | SdkAddressDerivation |
| `solana_pubkey.Pubkey.from_str_const` | SdkConstant |
| `solana_pubkey.Pubkey.new_from_array` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.to_bytes` | SdkTypeModels (HM-A) |
| `solana_rent.Rent` | RuntimeRent |
| `solana_rent.Rent.Insts.Solana_sysvarSysvar.get` | RuntimeRent |
| `solana_rent.Rent.is_exempt` | RuntimeRent |
| `solana_rent.Rent.minimum_balance` | RuntimeRent |
| `solana_sdk_ids.bpf_loader.id` | SdkConstant |
| `solana_sdk_ids.bpf_loader_upgradeable.id` | SdkConstant |
| `solana_sdk_ids.loader_v4.id` | SdkConstant |
| `solana_sdk_ids.native_loader.id` | SdkConstant |
| `solana_sdk_ids.system_program.id` | SdkConstant |
| `solana_sha256_hasher.hashv` | RuntimeSha256Value |
| `solana_system_interface.instruction.allocate` | SdkInstructionBuilders |
| `solana_system_interface.instruction.allocate_with_seed` | SdkInstructionBuilders |
| `solana_system_interface.instruction.assign` | SdkInstructionBuilders |
| `solana_system_interface.instruction.assign_with_seed` | SdkInstructionBuilders |
| `solana_system_interface.instruction.create_account` | SdkInstructionBuilders |
| `solana_system_interface.instruction.create_account_with_seed` | SdkInstructionBuilders |
| `solana_system_interface.instruction.transfer` | SdkInstructionBuilders |
