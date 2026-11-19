# Round 20 axiom audit

All literal outputs, including unsuccessful elaborations, are in COMPILES.json. Only the exact-source exit-zero entries are accepted evidence. Every printed external was checked against the pinned external-declaration inventory. Final theorem closures contain the three permitted logical axioms and pinned emitted declarations only. Each is mapped individually below.

The mapping reuses the [round-17 quotations](../BORROW-FIX-ROUND17-20261118-evidence/AXIOMS.md) and [round-18 additions](../BORROW-FIX-ROUND18-20261118-evidence/AXIOMS.md), from the Pool externals trust map at research `3dbb6b35d88` and `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv`. Runtime/preparation source definitions conservatively reach unused branches. Those declarations are not all observations in ObsLayout20. The new digest canonicality lemmas reach no opaque declaration. The single then_some observation belongs to CoreOptionResultCombinators; no universal return clause is added.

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
| `alloc.rc.Rc` | S2TrustedSdkBorrow |
| `core.bool.Bool.then_some` | CoreOptionResultCombinators (HM-C) |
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
| `core.str.converts.from_utf8` | TrustedStd |
| `core.str.error.Utf8Error` | TrustedStd |
| `propext` | Standard logical axiom |
| `solana_account_info.AccountInfo.Insts.CoreCloneClone.clone` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_is_empty` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.data_len` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.impl.lamports` | S2TrustedSdkBorrow |
| `solana_account_info.AccountInfo.try_borrow_data` | S2TrustedSdkBorrow |
| `solana_hash.Hash` | SdkTypeModels (HM-A) |
| `solana_hash.Hash.to_bytes` | SdkTypeModels (HM-A) |
| `solana_instruction.account_meta.AccountMeta.new` | SdkInstructionBuilders |
| `solana_instruction.account_meta.AccountMeta.new_readonly` | SdkInstructionBuilders |
| `solana_program.program.invoke` | RuntimeCpi |
| `solana_program.program.invoke_signed` | RuntimeCpi |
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

The key carrier is the shared X21 declaration. Hash-to-bytes is assigned SdkTypeModels; its composition with hashv belongs to RuntimeSha256Value. No new behaviour row is proposed or adopted by this audit.
