# Round 24 axiom audit

Final exact-source closures contain the three permitted logical axioms and 63 pinned emitted declarations (qualified and unqualified printed spellings are retained below). Literal outputs, including unsuccessful attempts, are in COMPILES.json. Only clean exact-source exit-zero entries establish proofs.

Trust maps of record and quotations are reused from the accepted [round 22 audit](../BORROW-FIX-ROUND22-20261118-evidence/AXIOMS.md). Conservative closures include dormant branches. A listed declaration does not assert that its call was reached.

| Printed declaration | Trust row |
|---|---|
| `AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D) |
| `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D) |
| `AspisX2.account_write.invoke_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `AspisX2.account_write.invoke_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `AspisX2.account_write.invoke_for_return_data_v1` | RuntimeCpi + RuntimeReturnData |
| `AspisX2.account_write.invoke_signed_copy_owner_and_account_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `AspisX2.account_write.invoke_signed_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `AspisX2.account_write.invoke_signed_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `AspisX2.account_write.write_account_data_v1` | AccountWriteBoundary |
| `AspisX2.alloc.rc.Rc` | S2TrustedSdkBorrow |
| `AspisX2.alloc.vec.Vec.into_boxed_slice` | AllocatorABICompilerSourceToELF + TrustedStd |
| `AspisX2.core.bool.Bool.then_some` | CoreOptionResultCombinators (HM-C) |
| `AspisX2.core.cell.Ref` | S2TrustedSdkBorrow |
| `AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | S2TrustedSdkBorrow |
| `AspisX2.core.cell.RefCell` | S2TrustedSdkBorrow |
| `AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators (HM-C); adopted owner item 14 |
| `AspisX2.core.option.Option.as_ref` | CoreOptionResultCombinators (HM-C) |
| `AspisX2.core.option.Option.unwrap_or_default` | CoreOptionResultCombinators (HM-C) |
| `AspisX2.core.result.Result.and_then` | CoreOptionResultCombinators (HM-C) |
| `AspisX2.core.result.Result.is_err` | CoreOptionResultCombinators (HM-C) |
| `AspisX2.core.result.Result.is_ok_and` | CoreOptionResultCombinators (HM-C) |
| `AspisX2.core.result.Result.ok` | CoreOptionResultCombinators (HM-C) |
| `AspisX2.core.slice.Slice.chunks` | CoreSliceIteratorModel (HM-B) |
| `AspisX2.core.slice.iter.Chunks` | CoreSliceIteratorModel (HM-B) |
| `AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` | CoreSliceIteratorModel (HM-B) |
| `AspisX2.core.str.converts.from_utf8` | TrustedStd |
| `AspisX2.core.str.error.Utf8Error` | TrustedStd |
| `AspisX2.processor.runtime_stack_height_v1` | RuntimeStackHeight |
| `AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone` | S2TrustedSdkBorrow |
| `AspisX2.solana_account_info.AccountInfo.data_is_empty` | S2TrustedSdkBorrow |
| `AspisX2.solana_account_info.AccountInfo.data_len` | S2TrustedSdkBorrow |
| `AspisX2.solana_account_info.AccountInfo.impl.lamports` | S2TrustedSdkBorrow |
| `AspisX2.solana_account_info.AccountInfo.try_borrow_data` | S2TrustedSdkBorrow |
| `AspisX2.solana_hash.Hash.to_bytes` | SdkTypeModels (HM-A) |
| `AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT` | SdkConstant |
| `AspisX2.solana_instruction.account_meta.AccountMeta.new` | SdkInstructionBuilders |
| `AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly` | SdkInstructionBuilders |
| `AspisX2.solana_program.program.invoke` | RuntimeCpi |
| `AspisX2.solana_program.program.invoke_signed` | RuntimeCpi |
| `AspisX2.solana_program.program.set_return_data` | RuntimeReturnData |
| `AspisX2.solana_pubkey.Pubkey.create_program_address` | SdkAddressDerivation |
| `AspisX2.solana_pubkey.Pubkey.create_with_seed` | SdkAddressDerivation |
| `AspisX2.solana_pubkey.Pubkey.find_program_address` | SdkAddressDerivation |
| `AspisX2.solana_pubkey.Pubkey.from_str_const` | SdkConstant |
| `AspisX2.solana_pubkey.Pubkey.new_from_array` | SdkTypeModels (HM-A) |
| `AspisX2.solana_pubkey.Pubkey.to_bytes` | SdkTypeModels (HM-A) |
| `AspisX2.solana_rent.Rent` | RuntimeRent |
| `AspisX2.solana_rent.Rent.is_exempt` | RuntimeRent |
| `AspisX2.solana_rent.Rent.minimum_balance` | RuntimeRent |
| `AspisX2.solana_sdk_ids.bpf_loader.id` | SdkConstant |
| `AspisX2.solana_sdk_ids.loader_v4.id` | SdkConstant |
| `AspisX2.solana_sdk_ids.native_loader.id` | SdkConstant |
| `AspisX2.solana_sdk_ids.system_program.id` | SdkConstant |
| `AspisX2.solana_system_interface.instruction.allocate_with_seed` | SdkInstructionBuilders |
| `AspisX2.solana_system_interface.instruction.assign_with_seed` | SdkInstructionBuilders |
| `AspisX2.solana_system_interface.instruction.create_account_with_seed` | SdkInstructionBuilders |
| `AspisX2.solana_system_interface.instruction.transfer` | SdkInstructionBuilders |
| `Classical.choice` | Standard logical axiom |
| `Quot.sound` | Standard logical axiom |
| `Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D) |
| `Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D) |
| `account_write.invoke_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_for_return_data_v1` | RuntimeCpi + RuntimeReturnData |
| `account_write.invoke_signed_copy_owner_and_account_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_signed_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_signed_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.write_account_data_v1` | AccountWriteBoundary |
| `alloc.rc.Rc` | S2TrustedSdkBorrow |
| `alloc.vec.Vec.into_boxed_slice` | AllocatorABICompilerSourceToELF + TrustedStd |
| `core.bool.Bool.then_some` | CoreOptionResultCombinators (HM-C) |
| `core.cell.Ref` | S2TrustedSdkBorrow |
| `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | S2TrustedSdkBorrow |
| `core.cell.RefCell` | S2TrustedSdkBorrow |
| `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators (HM-C); adopted owner item 14 |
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
| `propext` | Standard logical axiom |
| `solana_account_info.AccountInfo.Insts.CoreCloneClone.clone` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_is_empty` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_len` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.impl.lamports` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.try_borrow_data` | S2TrustedSdkBorrow |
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
| `solana_rent.Rent.is_exempt` | RuntimeRent |
| `solana_rent.Rent.minimum_balance` | RuntimeRent |
| `solana_sdk_ids.bpf_loader.id` | SdkConstant |
| `solana_sdk_ids.bpf_loader_upgradeable.id` | SdkConstant |
| `solana_sdk_ids.loader_v4.id` | SdkConstant |
| `solana_sdk_ids.native_loader.id` | SdkConstant |
| `solana_sdk_ids.system_program.id` | SdkConstant |
| `solana_sha256_hasher.hashv` | RuntimeSha256Value |
| `solana_system_interface.instruction.allocate_with_seed` | SdkInstructionBuilders |
| `solana_system_interface.instruction.assign_with_seed` | SdkInstructionBuilders |
| `solana_system_interface.instruction.create_account_with_seed` | SdkInstructionBuilders |
| `solana_system_interface.instruction.transfer` | SdkInstructionBuilders |

The new universal Bool.then_some equation is a candidate std premise in CoreOptionResultCombinators, precondition none. LegacyRegistryMode24 is a candidate caller configuration restriction, not an SDK contract or a universal property of loaded policies. Neither adds an axiom.
