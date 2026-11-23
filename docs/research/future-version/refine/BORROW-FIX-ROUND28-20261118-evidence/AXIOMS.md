# Round 28 axiom audit

Final compiled sources only (see COMPILES.json for the printed output of every module).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `AspisRefine.BorrowFix28.genesis_whole_and_consistent28` | propext, Classical.choice, Quot.sound | 55 externals of the pinned AspisX2 emission, listed below |
| the other top theorems of the round (`load_relative28`, `select_genesis_zeroed28`, `prepare_genesis_zeroed28`, `plan_relative28`, `settle_relative28`, `write_genesis_zeroed28`, `genesis_sites28`, `genesis_antecedent28`, `obs_consistent28`) | same three | subsets of the same list; the per-theorem counts are in COMPILES.json |
| `data_handles_distinct28`, `ref_guards_distinct28` | propext (and Quot.sound where printed) | `solana_pubkey.Pubkey`, `alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell` |

No sorryAx, no ofReduceBool, no axiom declared by a non-emission module, no `native_decide`.

## The 55 declarations in the axiom output of `genesis_whole_and_consistent28`

Each is an opaque external declared in the pinned AspisX2 `TypesExternal.lean` / `FunsExternal.lean`; its behaviour enters a proof only through an adopted contract row or through one named primitive observation of Obs28 (see PREMISES.md).

| Declaration | Where it is used by the genesis path | Row family |
|---|---|---|
| `Slice.Insts.CoreCmpPartialEqArray.eq` | named by the statement or a handler body the proofs step through | slice and array comparison (`poolSliceArrayEq`, `poolSliceArrayNe`) |
| `Slice.Insts.CoreCmpPartialEqArray.ne` | named by the statement or a handler body the proofs step through | slice and array comparison (`poolSliceArrayEq`, `poolSliceArrayNe`) |
| `account_write.invoke_copy_two_v1` | named by the statement or a handler body the proofs step through | copy boundary (RuntimeCpi / S2 copy rows) |
| `account_write.invoke_copy_v1` | named by the statement or a handler body the proofs step through | copy boundary (RuntimeCpi / S2 copy rows) |
| `account_write.invoke_signed_copy_owner_and_account_v1` | named by the statement or a handler body the proofs step through | copy boundary (RuntimeCpi / S2 copy rows) |
| `account_write.invoke_signed_copy_two_v1` | named by the statement or a handler body the proofs step through | copy boundary (RuntimeCpi / S2 copy rows) |
| `account_write.invoke_signed_copy_v1` | named by the statement or a handler body the proofs step through | copy boundary (RuntimeCpi / S2 copy rows) |
| `account_write.write_account_data_v1` | named by the statement or a handler body the proofs step through | checked write (write rows) |
| `alloc.rc.Rc` | named by the statement or a handler body the proofs step through | type |
| `core.cell.Ref` | named by the statement or a handler body the proofs step through | S2 borrow |
| `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | named by the statement or a handler body the proofs step through | S2 borrow |
| `core.cell.RefCell` | named by the statement or a handler body the proofs step through | S2 borrow |
| `core.option.Option.unwrap_or_default` | named by the statement or a handler body the proofs step through | option/result combinators (`poolDeposit10`) |
| `core.result.Result.and_then` | named by the statement or a handler body the proofs step through | option/result combinators |
| `core.result.Result.is_err` | named by the statement or a handler body the proofs step through | option/result combinators |
| `core.result.Result.is_ok_and` | named by the statement or a handler body the proofs step through | option/result combinators |
| `core.result.Result.ok` | named by the statement or a handler body the proofs step through | option/result combinators |
| `core.slice.Slice.chunks` | named by the statement or a handler body the proofs step through | iterator model (`poolChunksM31_12`) |
| `core.slice.iter.Chunks` | named by the statement or a handler body the proofs step through | iterator model (`poolChunksM31_12`) |
| `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` | named by the statement or a handler body the proofs step through | iterator model (`poolChunksM31_12`) |
| `processor.runtime_stack_height_v1` | named by the statement or a handler body the proofs step through | RuntimeStackHeight |
| `solana_account_info.AccountInfo.Insts.CoreCloneClone.clone` | named by the statement or a handler body the proofs step through | S2 borrow and metadata rows |
| `solana_account_info.AccountInfo.data_is_empty` | named by the statement or a handler body the proofs step through | S2 borrow and metadata rows |
| `solana_account_info.AccountInfo.data_len` | named by the statement or a handler body the proofs step through | S2 borrow and metadata rows |
| `solana_account_info.AccountInfo.impl.lamports` | named by the statement or a handler body the proofs step through | S2 borrow and metadata rows |
| `solana_account_info.AccountInfo.try_borrow_data` | named by the statement or a handler body the proofs step through | S2 borrow and metadata rows |
| `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT` | named by the statement or a handler body the proofs step through | RuntimeStackHeight |
| `solana_instruction.account_meta.AccountMeta.new` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (`poolAccountMeta`) |
| `solana_instruction.account_meta.AccountMeta.new_readonly` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (`poolAccountMeta`) |
| `solana_program.program.invoke` | named by the statement or a handler body the proofs step through | RuntimeCpi |
| `solana_program.program.invoke_signed` | named by the statement or a handler body the proofs step through | RuntimeCpi |
| `solana_pubkey.Pubkey` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_pubkey.Pubkey.create_program_address` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_pubkey.Pubkey.find_program_address` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_pubkey.Pubkey.from_str_const` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_pubkey.Pubkey.new_from_array` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_pubkey.Pubkey.to_bytes` | named by the statement or a handler body the proofs step through | SdkTypeModels / SdkAddressDerivation |
| `solana_rent.Rent` | named by the statement or a handler body the proofs step through | Rent (Rent exemption observation) |
| `solana_rent.Rent.Insts.Solana_sysvarSysvar.get` | named by the statement or a handler body the proofs step through | Rent (Rent exemption observation) |
| `solana_rent.Rent.is_exempt` | named by the statement or a handler body the proofs step through | Rent (Rent exemption observation) |
| `solana_rent.Rent.minimum_balance` | named by the statement or a handler body the proofs step through | Rent (Rent exemption observation) |
| `solana_sdk_ids.bpf_loader.id` | named by the statement or a handler body the proofs step through | SdkConstant |
| `solana_sdk_ids.bpf_loader_upgradeable.id` | named by the statement or a handler body the proofs step through | SdkConstant |
| `solana_sdk_ids.loader_v4.id` | named by the statement or a handler body the proofs step through | SdkConstant |
| `solana_sdk_ids.native_loader.id` | named by the statement or a handler body the proofs step through | SdkConstant |
| `solana_sdk_ids.system_program.id` | named by the statement or a handler body the proofs step through | SdkConstant |
| `solana_system_interface.instruction.allocate` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (named by the System-call shape of Statement26; not called in this mode) |
| `solana_system_interface.instruction.allocate_with_seed` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (named by the System-call shape of Statement26; not called in this mode) |
| `solana_system_interface.instruction.assign` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (named by the System-call shape of Statement26; not called in this mode) |
| `solana_system_interface.instruction.assign_with_seed` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (named by the System-call shape of Statement26; not called in this mode) |
| `solana_system_interface.instruction.create_account` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (named by the System-call shape of Statement26; not called in this mode) |
| `solana_system_interface.instruction.create_account_with_seed` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (named by the System-call shape of Statement26; not called in this mode) |
| `solana_system_interface.instruction.transfer` | named by the statement or a handler body the proofs step through | SdkInstructionBuilders (named by the System-call shape of Statement26; not called in this mode) |
