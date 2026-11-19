# Round 21 axiom audit

COMPILES.json contains the literal outputs for all attempts. Only the exact-source exit-zero entries are accepted proof evidence. Every nonlogical printed name occurs in the installed pinned external inventory. The final closures contain only the permitted logical axioms and emitted external declarations.

The individual mapping below reuses the [round-17 quotations](../BORROW-FIX-ROUND17-20261118-evidence/AXIOMS.md), [round-18 additions](../BORROW-FIX-ROUND18-20261118-evidence/AXIOMS.md) and [round-20 audit](../BORROW-FIX-ROUND20-20261118-evidence/AXIOMS.md). Maps of record: research `3dbb6b35d88`, `ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv`, and repository `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv`. Conservative source-definition closures reach unused branches; a printed name alone does not assert a reached observation.

| Printed declaration | Trust row |
|---|---|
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
| `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators (HM-C); behavioural candidate C remains unadopted |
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

RuntimeCpi: “a CPI changes no account it is not passed as writable”; the constructed Token occurrence proves the adopted METAS-form unpassed clause. The full root physical trace is not constructed here. RuntimeReturnData supplies the clear/invoke/get boundary; it does not supply verifier acceptance. AccountWriteBoundary supplies the four displayed successful writes, conditional on their primitive observations.

CoreOptionResultCombinators names the pinned Rust core/alloc semantics. Candidate C is still separately proposed: “Comparing two optional whole numbers for equality never fails and gives the right answer.” Its two necessary occurrences are compiled, not silently adopted. Neither `candidate_instance21` nor the conservative boundary axiom output is an adoption.

The UTF8 observation returns literally the same ASCII seed bytes. Hash-to-bytes is SdkTypeModels, composed with RuntimeSha256Value for hashv. FIND/CREATE checks retain the same appended bump, seed bytes and program. The separately checked boxed-slice table returns exactly the input bytes; successful allocation and successful verifier decoding are not proved by that table. No new universal totality row is inferred.
