# Round 13 external-declaration audit

The literal per-declaration outputs are in COMPILES.json. Every nonlogical declaration in the final successful closures is listed below. Standard logical axioms are propext, Classical.choice and Quot.sound. All other names below are declarations in pinned AspisX2 TypesExternal/FunsExternal. A conservative closure can include a contract or unselected branch; it does not prove a reached call. The finite functionality theorems use only logical axioms and emitted type carriers.

## CoreArraySliceOps

“The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used” (D:584; PM:2–3).

- `Slice.Insts.CoreCmpPartialEqArray.eq`
- `Slice.Insts.CoreCmpPartialEqArray.ne`

## S2TrustedSdkBorrow

“data-borrow and RefCell guard semantics” (D:479); “each non-duplicate AccountInfo has its own freshly created Rc<RefCell<..>> for lamports and data, with no borrow outstanding” (R:141); “a duplicate entry (dup marker) is an Rc clone of the earlier AccountInfo, so it shares both cells” (R:142); metadata: “Contract: return the value, or abort the instruction” (R:107; PM:23–26). The selected load/write results do not themselves prove the runtime input-cell interpretation.

- `alloc.rc.Rc`
- `core.cell.Ref`
- `core.cell.RefCell`
- `core.cell.Ref.Insts.CoreOpsDerefDeref.deref`
- `solana_account_info.AccountInfo.try_borrow_data`
- `solana_account_info.AccountInfo.data_is_empty`
- `solana_account_info.AccountInfo.data_len`

## SdkTypeModels

“Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578; PM:34–35,40–41,73). The record distinguishes the successful byte inverse from constructor totality.

- `solana_pubkey.Pubkey`
- `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq`
- `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref`
- `solana_pubkey.Pubkey.new_from_array`
- `solana_pubkey.Pubkey.to_bytes`

## SdkAddressDerivation

“find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses” (R:69; PM:38–39). The record does not infer global return totality from this row.

- `solana_pubkey.Pubkey.create_program_address`
- `solana_pubkey.Pubkey.find_program_address`

## CoreOptionResultCombinators

“are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583; PM:11,13–16). Closure calls remain explicit.

- `core.option.Option.unwrap_or_default`
- `core.result.Result.and_then`
- `core.result.Result.is_err`
- `core.result.Result.is_ok_and`
- `core.result.Result.ok`

## CoreSliceIteratorModel

“behave as the pinned Rust core library” (D:579); P14:17: “CoreSliceIteratorModel (HM-B) new member: slice Chunks”. The U8 adopted predicate is a successful projection. The M31 proposition adds totality; it is now adopted by owner decision item 11 and remains separately named `chunksTotality13`. This adoption does not extend to the other standard-library rows. Their return content is exposed as separate premises in the theorem statements and table. The multiline next declaration is in pinned FunsExternal.lean:171–176, SHA256 633b0c94ba4a5b7439c2187086a835767dc90170d241ac9fb8119fe58df627ed. It is an emitted declaration, not a lane-added axiom.

- `core.slice.Slice.chunks`
- `core.slice.iter.Chunks`
- `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next`

## SdkInstructionBuilders

“new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false” (PM:28–29). These are inherited `Fixed10` dependencies, not a completed transfer plan.

- `solana_instruction.account_meta.AccountMeta.new`
- `solana_instruction.account_meta.AccountMeta.new_readonly`

## AccountWriteBoundary

“after the call, the account's data equals the old data with the stated bytes at the stated offset (or the stated fill) ... every other field of that account and every other account are unchanged; a failed borrow is an error return with nothing changed” (R:9,54; PM:59). Three positive site outcomes are explicit in ObsWrite13.

- `account_write.write_account_data_v1`

## SdkConstant

“constants by value, checked by hash” (R:35). This appears in the conservative closure of the page-selection helper's unselected genesis branch. No System id observation is assumed for ExistingSamePage.

- `solana_sdk_ids.system_program.id`

