# Round 23 axiom audit

Every literal output is in COMPILES.json. The joint witness has the same 52 pinned emitted declarations and three logical axioms as the accepted deposit witness. All nonlogical declarations occur in the pinned emission external inventory. The two separation proofs use propext and four opaque type carriers only.

Maps of record: research revision `3dbb6b35d88`, `ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv`; repository `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv`. The individual row quotations below are reused from accepted deposit audits. Conservative closures include dormant source branches; they do not assert those calls were reached.

| Printed declaration | Trust row |
|---|---|
| `Classical.choice` | Standard logical axiom |
| `Quot.sound` | Standard logical axiom |
| `Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D) |
| `Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D) |
| `account_write.invoke_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_signed_copy_owner_and_account_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_signed_copy_two_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.invoke_signed_copy_v1` | RuntimeCpi + S2TrustedSdkBorrow |
| `account_write.write_account_data_v1` | AccountWriteBoundary |
| `alloc.rc.Rc` | S2TrustedSdkBorrow |
| `core.cell.Ref` | S2TrustedSdkBorrow |
| `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | S2TrustedSdkBorrow |
| `core.cell.RefCell` | S2TrustedSdkBorrow |
| `core.option.Option.unwrap_or_default` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.and_then` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.is_err` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.is_ok_and` | CoreOptionResultCombinators (HM-C) |
| `core.result.Result.ok` | CoreOptionResultCombinators (HM-C) |
| `core.slice.Slice.chunks` | CoreSliceIteratorModel (HM-B) |
| `core.slice.iter.Chunks` | CoreSliceIteratorModel (HM-B) |
| `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` | CoreSliceIteratorModel (HM-B) |
| `processor.runtime_stack_height_v1` | RuntimeStackHeight |
| `propext` | Standard logical axiom |
| `solana_account_info.AccountInfo.Insts.CoreCloneClone.clone` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_is_empty` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_len` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.impl.lamports` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.try_borrow_data` | S2TrustedSdkBorrow |
| `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT` | SdkConstant |
| `solana_instruction.account_meta.AccountMeta.new` | SdkInstructionBuilders |
| `solana_instruction.account_meta.AccountMeta.new_readonly` | SdkInstructionBuilders |
| `solana_program.program.invoke` | RuntimeCpi |
| `solana_program.program.invoke_signed` | RuntimeCpi |
| `solana_pubkey.Pubkey` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.create_program_address` | SdkAddressDerivation |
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
| `solana_system_interface.instruction.allocate` | SdkInstructionBuilders |
| `solana_system_interface.instruction.assign` | SdkInstructionBuilders |
| `solana_system_interface.instruction.create_account` | SdkInstructionBuilders |
| `solana_system_interface.instruction.transfer` | SdkInstructionBuilders |

Owner decision item 12 adopts the existing PubkeyBytesTotality14 predicate. Item 13 adopts the occurrence separation contract in this round. Both remain explicit contract hypotheses, never new axioms. The data/guard injectivity conclusions are proved from item 13 and the eight-key domain.
