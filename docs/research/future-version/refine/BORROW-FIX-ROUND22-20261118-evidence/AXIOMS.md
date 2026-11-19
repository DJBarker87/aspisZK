# Round 22 axiom audit

Literal outputs for every attempt are in COMPILES.json. Only exact-source exit-zero entries are proof evidence. Every printed nonlogical name occurs in the pinned external declaration inventory. Final closures contain only the permitted logical axioms and those emitted declarations.

The table reuses the round-17, round-18, round-20 and round-21 quotations. Maps of record: research `3dbb6b35d88`, `ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv`, and repository `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv`. Conservative closures include dormant source branches; this does not assert that those calls were reached.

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
| `AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get` | RuntimeRent |
| `AspisX2.solana_rent.Rent.is_exempt` | RuntimeRent |
| `AspisX2.solana_rent.Rent.minimum_balance` | RuntimeRent |
| `AspisX2.solana_sdk_ids.bpf_loader.id` | SdkConstant |
| `AspisX2.solana_sdk_ids.loader_v4.id` | SdkConstant |
| `AspisX2.solana_sdk_ids.native_loader.id` | SdkConstant |
| `AspisX2.solana_sdk_ids.system_program.id` | SdkConstant |
| `AspisX2.solana_system_interface.instruction.allocate` | SdkInstructionBuilders |
| `AspisX2.solana_system_interface.instruction.allocate_with_seed` | SdkInstructionBuilders |
| `AspisX2.solana_system_interface.instruction.assign` | SdkInstructionBuilders |
| `AspisX2.solana_system_interface.instruction.assign_with_seed` | SdkInstructionBuilders |
| `AspisX2.solana_system_interface.instruction.create_account` | SdkInstructionBuilders |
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

RuntimeCpi supplies the read-only verifier occurrence and the METAS-form unpassed clause for the signed Token occurrence. RuntimeReturnData supplies the one clear/invoke/get boundary and the Pool final return. The observation records the program reported by the return-data read and its exact bytes; it says nothing about the separate verifier execution’s reasons.

AccountWriteBoundary is instantiated at the four exact writes. S2TrustedSdkBorrow relates the same guards, release functions and carried cells at repeated sites. The UTF8 result is the identical ASCII seed. FIND and CREATE agree on the full seed list, appended bump and program. The boxed-slice allocation table returns exactly the input bytes; its functionality does not infer allocation success.

Owner decisions 12–14 adopt the previously named A, B and C rows: address-to-bytes totality, distinct-address data/borrow separation, and Option-U64 equality totality. The explicit `candidateC` binder is the adopted Option predicate, not a new axiom. No additional candidate row is needed. No general allocation, PDA or CPI totality is inferred.
