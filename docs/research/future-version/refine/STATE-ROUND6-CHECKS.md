# STATE round 6 — compiler output

Status: target not yet established.

No committed-success marker-preservation theorem is claimed.

## AspisStateFreshExclusion6 — STATE1-r6-fresh-01

```text
AspisRefine.State.Runtime6.fresh_plan_excludes_occupied : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (state : AspisX2.PhysicalAccountState)
  (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (state key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (account : AspisX2.solana_account_info.AccountInfo)
  (ownerRead : account.owner = (state account.key).copied_owner) (expected : solana_pubkey.Pubkey)
  (bytes : Aeneas.Std.Usize) (preparation : AspisX2.processor.FreshPdaPreparationV1)
  (accepted :
    AspisX2.processor.plan_fresh_program_pda account program expected bytes =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)),
  ¬AspisRefine.State.Occupied program state account.key
'AspisRefine.State.Runtime6.fresh_plan_excludes_occupied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_sdk_ids.system_program.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## AspisStateRuntime6 — STATE1-r6-runtime-01

```text
def AspisContracts.RuntimeFaithfulPool6 : (program : solana_pubkey.Pubkey) →
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) →
    (data : Aeneas.Std.Slice Aeneas.Std.U8) →
      (unsigned : AspisX2.InvocationPostState) →
        (signed : AspisX2.SignedInvocationPostState) →
          (verifier : AspisX2.InvocationPostState) →
            (writePost : AspisX2.WriteDataPostState) → (root : AspisRefine.Payment.Execution21) → Prop :=
fun program accounts data unsigned signed verifier writePost root =>
  AspisRefine.State.Runtime6.FaithfulLogs6
    (fun log =>
      AspisRefine.State.Log5.processTrace5 program accounts data [] =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log))
    unsigned signed verifier writePost root
def AspisRefine.State.Runtime6.FaithfulLogs6 : {R : Type} →
  (successLogs : List (AspisRefine.Pool.Combined30.Entry R) → Prop) →
    (unsigned : AspisX2.InvocationPostState) →
      (signed : AspisX2.SignedInvocationPostState) →
        (verifier : AspisX2.InvocationPostState) →
          (writePost : AspisX2.WriteDataPostState) → (root : AspisRefine.Payment.Execution21) → Prop :=
fun {R} successLogs unsigned signed verifier writePost root =>
  root.RootSuccess →
    ∀ (log : List (AspisRefine.Pool.Combined30.Entry R)),
      successLogs log → AspisRefine.Pool.Faithful31.Endpoint unsigned signed verifier writePost log root
def AspisContracts.RuntimeAtomic6 : (transaction : AspisRefine.Payment.Transaction21) → Prop :=
fun transaction => transaction.committed = Bool.false → transaction.after = transaction.before
@AspisRefine.State.Runtime6.terminal_instance_eq31 : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (runtime : R)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (root : AspisRefine.Payment.Execution21),
  AspisRefine.State.Runtime6.FaithfulLogs6
      (fun log =>
        ∃ after,
          AspisRefine.Pool.Combined30.run inst program accounts data slot rent runtime [] =
            Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), log))
      unsigned signed verifier writePost root ↔
    AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime unsigned signed verifier writePost
      root
AspisRefine.State.Runtime6.process_endpoint : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (root : AspisRefine.Payment.Execution21)
  (runtimeFaithfulPool6 :
    AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost root)
  (committed : root.RootSuccess)
  (success :
    AspisX2.processor.process_instruction program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  ∃ log,
    AspisRefine.State.Log5.processTrace5 program accounts data [] =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log) ∧
      root.post = AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost root.pre log
AspisRefine.State.Runtime6.failed_transaction_unchanged : ∀ (transaction : AspisRefine.Payment.Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction) (failed : transaction.committed = Bool.false)
  (key : solana_pubkey.Pubkey), transaction.after key = transaction.before key
AspisRefine.State.Runtime6.failed_transaction_fields : ∀ (transaction : AspisRefine.Payment.Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction) (failed : transaction.committed = Bool.false)
  (key : solana_pubkey.Pubkey),
  (transaction.after key).copied_owner = (transaction.before key).copied_owner ∧
    (↑(transaction.after key).copied_data.deref).length = (↑(transaction.before key).copied_data.deref).length ∧
      (transaction.after key).copied_data = (transaction.before key).copied_data
AspisRefine.State.Runtime6.pool_satisfier : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (entry : AspisX2.PhysicalAccountState)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (ix : AspisX2.solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
  (success :
    AspisRefine.State.Log5.processTrace5 program accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log)),
  AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
    (AspisRefine.Payment.Execution21.call ix accounts signers entry
      (AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost entry log) Bool.true
      (AspisRefine.Payment.Execution21.atom entry
        (AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost entry log)))
AspisRefine.State.Runtime6.pool_endpoint_violator : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (entry final : AspisX2.PhysicalAccountState)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (ix : AspisX2.solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
  (body : AspisRefine.Payment.Execution21)
  (success :
    AspisRefine.State.Log5.processTrace5 program accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log))
  (different : final ≠ AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost entry log),
  ¬AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
      (AspisRefine.Payment.Execution21.call ix accounts signers entry final Bool.true body)
AspisRefine.State.Runtime6.atomic_iff : ∀ (transaction : AspisRefine.Payment.Transaction21)
  (failed : transaction.committed = Bool.false),
  AspisContracts.RuntimeAtomic6 transaction ↔ transaction.rolledBack = transaction.before
'AspisContracts.RuntimeFaithfulPool6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisContracts.RuntimeAtomic6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Runtime6.terminal_instance_eq31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.State.Runtime6.process_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.Runtime6.failed_transaction_unchanged' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Runtime6.failed_transaction_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Runtime6.pool_satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.Runtime6.pool_endpoint_violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.Runtime6.atomic_iff' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
```

## AspisStateRuntimeTests6 — STATE1-r6-tests-01

```text
AspisRefine.State.Runtime6.structural_joint_satisfier : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (entry : AspisX2.PhysicalAccountState) (ix : AspisX2.solana_instruction.Instruction)
  (signers : List solana_pubkey.Pubkey)
  (success :
    AspisX2.processor.process_instruction program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  ∃ root transaction,
    AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost root ∧
      root.RootSuccess ∧
        root.pre = entry ∧
          AspisContracts.RuntimeAtomic6 transaction ∧ transaction.committed = Bool.false ∧ transaction.before = entry
AspisRefine.State.Runtime6.atomic_endpoint_violator : ∀ (entry different : AspisX2.PhysicalAccountState)
  (changed : different ≠ entry),
  ¬AspisContracts.RuntimeAtomic6
      { instructions := [], before := entry, entry := entry, tentative := entry, rolledBack := different,
        committed := Bool.false }
'AspisRefine.State.Runtime6.structural_joint_satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.Runtime6.atomic_endpoint_violator' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
```

## AspisStateTerminalRoute6 — STATE1-r6-route-05

```text
AspisStateTerminalRoute6.lean:42:13: warning: This simp argument is unused:
  StateT.instMonad

Hint: Omit it from the simp argument list.
  [apply] simp only [Bind.bind, StateT.bind, StateT.pure, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain,
    emptyResult, clear, stack, top, magicResult, notI, notC, notD, isQ, clockResult, rentResult, Aeneas.Std.bind_ok,
    Aeneas.Std.lift, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry, long, Bool.false_eq_true,
    ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalRoute6.lean:42:52: warning: This simp argument is unused:
  StateT.pure

Hint: Omit it from the simp argument list.
  [apply] simp only [StateT.instMonad, Bind.bind, StateT.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain,
    emptyResult, clear, stack, top, magicResult, notI, notC, notD, isQ, clockResult, rentResult, Aeneas.Std.bind_ok,
    Aeneas.Std.lift, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry, long, Bool.false_eq_true,
    ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalRoute6.lean:46:4: warning: This simp argument is unused:
  Aeneas.Std.uncurry

Hint: Omit it from the simp argument list.
  [apply] simp only [StateT.instMonad, Bind.bind, StateT.bind, StateT.pure, MonadLift.monadLift, liftM,
    MonadLiftT.monadLift, plain, emptyResult, clear, stack, top, magicResult, notI, notC, notD, isQ, clockResult,
    rentResult, Aeneas.Std.bind_ok, Aeneas.Std.lift, core.result.Result.Insts.CoreOpsTry.branch, long,
    Bool.false_eq_true, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalRoute6.lean:56:36: warning: This simp argument is unused:
  Aeneas.Std.uncurry

Hint: Omit it from the simp argument list.
  [apply] simp only [h, Aeneas.Std.bind_ok, okIsErr, StateT.bind, plain, Bool.false_eq_true, Aeneas.Std.bind_tc_eq,
    ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.State.Runtime6.terminal_route_logs : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data empty magic : Aeneas.Std.Slice Aeneas.Std.U8) (height : Aeneas.Std.Usize) (clock : AspisX2.solana_clock.Clock)
  (rent : AspisX2.solana_rent.Rent),
  (Aeneas.Std.Array.empty Aeneas.Std.U8).to_slice = empty →
    AspisX2.solana_program.program.set_return_data empty = Aeneas.Std.Result.ok () →
      AspisX2.processor.runtime_stack_height_v1 = Aeneas.Std.Result.ok height →
        AspisX2.processor.require_transaction_level_invocation_v1 height =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
          ¬data.len < 4#usize →
            Aeneas.Std.core.slice.index.Slice.index
                  (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) data { «end» := 4#usize } =
                Aeneas.Std.Result.ok magic →
              AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                    (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8] ⋯) =
                  Aeneas.Std.Result.ok Bool.false →
                AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                      (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8] ⋯) =
                    Aeneas.Std.Result.ok Bool.false →
                  AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                        (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8] ⋯) =
                      Aeneas.Std.Result.ok Bool.false →
                    AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                          (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8] ⋯) =
                        Aeneas.Std.Result.ok Bool.true →
                      AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok clock) →
                        AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok rent) →
                          AspisX2.core.result.Result.is_err (Aeneas.Std.core.result.Result.Ok ()) =
                              Aeneas.Std.Result.ok Bool.false →
                            ∀ (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1)),
                              AspisRefine.State.Log5.processTrace5 program accounts data [] =
                                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log) ↔
                                AspisRefine.Pool.Combined30.run
                                    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                    program accounts data clock.slot rent () [] =
                                  Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), ()), log)
'AspisRefine.State.Runtime6.terminal_route_logs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.Runtime6.terminal_processor_instance_eq31 : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data empty magic : Aeneas.Std.Slice Aeneas.Std.U8) (height : Aeneas.Std.Usize) (clock : AspisX2.solana_clock.Clock)
  (rent : AspisX2.solana_rent.Rent),
  (Aeneas.Std.Array.empty Aeneas.Std.U8).to_slice = empty →
    AspisX2.solana_program.program.set_return_data empty = Aeneas.Std.Result.ok () →
      AspisX2.processor.runtime_stack_height_v1 = Aeneas.Std.Result.ok height →
        AspisX2.processor.require_transaction_level_invocation_v1 height =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
          ¬data.len < 4#usize →
            Aeneas.Std.core.slice.index.Slice.index
                  (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) data { «end» := 4#usize } =
                Aeneas.Std.Result.ok magic →
              AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                    (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8] ⋯) =
                  Aeneas.Std.Result.ok Bool.false →
                AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                      (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8] ⋯) =
                    Aeneas.Std.Result.ok Bool.false →
                  AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                        (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8] ⋯) =
                      Aeneas.Std.Result.ok Bool.false →
                    AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 magic
                          (Aeneas.Std.Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8] ⋯) =
                        Aeneas.Std.Result.ok Bool.true →
                      AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok clock) →
                        AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok rent) →
                          AspisX2.core.result.Result.is_err (Aeneas.Std.core.result.Result.Ok ()) =
                              Aeneas.Std.Result.ok Bool.false →
                            ∀ (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
                              (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
                              (root : AspisRefine.Payment.Execution21),
                              AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier
                                  writePost root ↔
                                AspisContracts.RuntimeFaithful31
                                  AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                  program accounts data clock.slot rent () unsigned signed verifier writePost root
'AspisRefine.State.Runtime6.terminal_processor_instance_eq31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```
