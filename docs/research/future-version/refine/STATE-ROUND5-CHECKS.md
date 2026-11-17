# STATE round 5 — recorded #check output

Status: target not yet established. No marker-preservation theorem is claimed.

## AspisStateDispatcherLogs5 — STATE1-r5-dispatch-01

```text
dispatchTrace5_simulation : ∀ (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
  Projects Prod.fst (dispatchTrace5 program_id accounts instruction_data log)
    (processor.dispatch_pool_instruction_v1 program_id accounts instruction_data)
'AspisRefine.State.Log5.dispatchTrace5_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
processTrace5_simulation : ∀ (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
  Projects Prod.fst (processTrace5 program_id accounts instruction_data log)
    (processor.process_instruction program_id accounts instruction_data)
'AspisRefine.State.Log5.processTrace5_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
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
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.Log5.process_success_logged : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8),
  AspisX2.processor.process_instruction program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
    ∃ log,
      AspisRefine.State.Log5.processTrace5 program accounts data [] =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log)
'AspisRefine.State.Log5.process_success_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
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
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

## AspisStateHandlerLogs5 — STATE1-r5-handlers-01

```text
@initializeTrace_simulation : ∀ {R : Type} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
  (rent : solana_rent.Rent) (runtime : R) (log : List (Entry R)),
  Projects Prod.fst
    (initializeTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime log)
    (pair_forest.process_pair_forest_initialize_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts
      instruction_data rent runtime)
'AspisRefine.State.Log5.initializeTrace_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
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
 Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@checkpointTrace_simulation : ∀ {R : Type} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
  (rent : solana_rent.Rent) (runtime : R) (log : List (Entry R)),
  Projects Prod.fst
    (checkpointTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime log)
    (pair_forest.process_pair_forest_checkpoint_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts
      instruction_data rent runtime)
'AspisRefine.State.Log5.checkpointTrace_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_ok_and,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@depositTrace_simulation : ∀ {R : Type} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
  (rent : solana_rent.Rent) (runtime : R) (log : List (Entry R)),
  Projects Prod.fst (depositTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime log)
    (pair_forest.process_pair_forest_deposit_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts
      instruction_data rent runtime)
'AspisRefine.State.Log5.depositTrace_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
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
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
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

## AspisStateLogAudit5 — STATE1-r5-audit-01

```text
@AspisRefine.State.Log5.initialize_success_logged : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent) (before after : R),
  AspisX2.pair_forest.process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent before =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), after) →
    ∃ log,
      AspisRefine.State.Log5.initializeTrace inst program accounts data rent before [] =
        Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), log)
@AspisRefine.State.Log5.checkpoint_success_logged : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent) (before after : R),
  AspisX2.pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent before =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), after) →
    ∃ log,
      AspisRefine.State.Log5.checkpointTrace inst program accounts data rent before [] =
        Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), log)
@AspisRefine.State.Log5.deposit_success_logged : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent) (before after : R),
  AspisX2.pair_forest.process_pair_forest_deposit_with_runtime_v1 inst program accounts data rent before =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), after) →
    ∃ log,
      AspisRefine.State.Log5.depositTrace inst program accounts data rent before [] =
        Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), log)
@AspisRefine.State.Log5.initialize_writes_log : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (created : AspisX2.pair_forest.InitializeCreatedV1) (master : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (lanes : Aeneas.Std.Slice (Aeneas.Std.Array Aeneas.Std.U8 768#usize))
  (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.State.Log5.initializeWrites accounts created master lanes initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out) →
    ∃ writes,
      out = initial ++ writes ∧ writes.length = 9 ∧ writes.all AspisRefine.Pool.Combined30.Entry.isWrite = Bool.true
@AspisRefine.State.Log5.checkpoint_writes_log : ∀ {R : Type}
  (checkpoint master : AspisX2.solana_account_info.AccountInfo) (size : Aeneas.Std.Usize)
  (checkpointImage : Aeneas.Std.Array Aeneas.Std.U8 192#usize) (masterImage : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.State.Log5.checkpointWrites checkpoint master size checkpointImage masterImage initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out) →
    ∃ writes,
      out = initial ++ writes ∧ writes.length = 2 ∧ writes.all AspisRefine.Pool.Combined30.Entry.isWrite = Bool.true
'AspisRefine.State.Log5.initialize_success_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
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
 Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Log5.checkpoint_success_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_ok_and,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Log5.deposit_success_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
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
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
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
'AspisRefine.State.Log5.initialize_writes_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Log5.checkpoint_writes_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## AspisStateRuntimeLogs5 — STATE1-r5-runtime-01

```text
@processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation : ∀ {R : Type}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R) (runtime : R) (payer : solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey) (account system_program_account : solana_account_info.AccountInfo)
  (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8)) (log : List (CallRecord R)),
  Projects eraseState
    (processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged PoolCpiRuntimeV1Inst) (runtime, log) payer
      payer_owner account system_program_account exact_bytes owner signer_seeds)
    (processor.create_or_allocate_pda_copy_owner_and_account_v1 PoolCpiRuntimeV1Inst runtime payer payer_owner account
      system_program_account exact_bytes owner signer_seeds)
'AspisRefine.State.Log5.processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@pair_forest_create_initialize_lane_if_needed_v1_simulation : ∀ {R : Type}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Usize)
  (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R) (log : List (CallRecord R)),
  Projects eraseState
    (pair_forest.create_initialize_lane_if_needed_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan
      lane payer_owner_after_creation (runtime, log))
    (pair_forest.create_initialize_lane_if_needed_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan lane
      payer_owner_after_creation runtime)
'AspisRefine.State.Log5.pair_forest_create_initialize_lane_if_needed_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@processor_create_or_allocate_pda_v1_simulation : ∀ {R : Type} (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (account system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8)) (log : List (CallRecord R)),
  Projects eraseState
    (processor.create_or_allocate_pda_v1 (logged PoolCpiRuntimeV1Inst) (runtime, log) payer payer_owner account
      system_program_account exact_bytes owner signer_seeds)
    (processor.create_or_allocate_pda_v1 PoolCpiRuntimeV1Inst runtime payer payer_owner account system_program_account
      exact_bytes owner signer_seeds)
'AspisRefine.State.Log5.processor_create_or_allocate_pda_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@processor_initialize_vault_account_simulation : ∀ {R : Type} (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R) (program_id pool : solana_pubkey.Pubkey)
  (mint vault_account token_program payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1)
  (log : List (CallRecord R)),
  Projects eraseState
    (processor.initialize_vault_account (logged PoolCpiRuntimeV1Inst) (runtime, log) program_id pool mint vault_account
      token_program payer payer_owner system_program_account preparation)
    (processor.initialize_vault_account PoolCpiRuntimeV1Inst runtime program_id pool mint vault_account token_program
      payer payer_owner system_program_account preparation)
'AspisRefine.State.Log5.processor_initialize_vault_account_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@pair_forest_create_initialize_accounts_v1_simulation : ∀ {R : Type}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (runtime : R)
  (log : List (CallRecord R)),
  Projects eraseState
    (pair_forest.create_initialize_accounts_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan
      (runtime, log))
    (pair_forest.create_initialize_accounts_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan runtime)
'AspisRefine.State.Log5.pair_forest_create_initialize_accounts_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@processor_create_or_allocate_pda_copy_v1_simulation : ∀ {R : Type}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R) (runtime : R)
  (payer account system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8)) (log : List (CallRecord R)),
  Projects eraseState
    (processor.create_or_allocate_pda_copy_v1 (logged PoolCpiRuntimeV1Inst) (runtime, log) payer account
      system_program_account exact_bytes owner signer_seeds)
    (processor.create_or_allocate_pda_copy_v1 PoolCpiRuntimeV1Inst runtime payer account system_program_account
      exact_bytes owner signer_seeds)
'AspisRefine.State.Log5.processor_create_or_allocate_pda_copy_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@pair_forest_create_checkpoint_account_if_needed_v1_simulation : ∀ {R : Type}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
  (preparation : processor.FreshPdaPreparationV1) (runtime : R) (log : List (CallRecord R)),
  Projects eraseState
    (pair_forest.create_checkpoint_account_if_needed_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts
      planned preparation (runtime, log))
    (pair_forest.create_checkpoint_account_if_needed_v1 processorPoolCpiRuntimeV1Inst program_id accounts planned
      preparation runtime)
'AspisRefine.State.Log5.pair_forest_create_checkpoint_account_if_needed_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@pair_forest_prepare_deposit_writable_page_v1_simulation : ∀ {R : Type}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (lane_account current_page : solana_account_info.AccountInfo)
  (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent) (runtime : R) (log : List (CallRecord R)),
  Projects eraseState
    (pair_forest.prepare_deposit_writable_page_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts
      lane_account current_page mode rent (runtime, log))
    (pair_forest.prepare_deposit_writable_page_v1 processorPoolCpiRuntimeV1Inst program_id accounts lane_account
      current_page mode rent runtime)
'AspisRefine.State.Log5.pair_forest_prepare_deposit_writable_page_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@pair_forest_settle_deposit_transfer_v1_simulation : ∀ {R : Type}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R) (runtime : R)
  (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
  (transfer_plan : vault.LegacyDepositTransferPlanV1) (log : List (CallRecord R)),
  Projects eraseState
    (pair_forest.settle_deposit_transfer_v1 (logged processorPoolCpiRuntimeV1Inst) (runtime, log) accounts token_start
      transfer_plan)
    (pair_forest.settle_deposit_transfer_v1 processorPoolCpiRuntimeV1Inst runtime accounts token_start transfer_plan)
'AspisRefine.State.Log5.pair_forest_settle_deposit_transfer_v1_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
```

## AspisStateScope5 — STATE1-r5-scope-01

```text
@AspisRefine.State.Scope5.terminal_rejection_faithful : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (runtime after : R)
  (error : AspisX2.solana_program_error.ProgramError) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.run inst program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Err error, after), log) →
    ∀ (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
      (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
      (root : AspisRefine.Payment.Execution21),
      AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime unsigned signed verifier writePost
        root
AspisRefine.State.Scope5.failed_root_unchanged : ∀ (ix : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (before tentative : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21),
  (AspisRefine.Payment.Execution21.call ix accounts signers before tentative Bool.false body).post = before
AspisRefine.State.Scope5.rejected_source_rollback_countermodel : ∀ (r : AspisRefine.Payment.PaymentRun19)
  (error : AspisX2.solana_program_error.ProgramError),
  AspisX2.pair_forest.process_pair_forest_terminal_v1
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 r.program r.accounts r.data
        r.slot r.rent r.before =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err error, r.after) →
    ∀ (ix : AspisX2.solana_instruction.Instruction),
      ix.program_id = r.program →
        ix.data.slice = r.data →
          ∀ (entry arbitrary : AspisX2.PhysicalAccountState),
            ∃ t,
              AspisRefine.Payment.TransactionRealisation21 (fun x x_1 => True) (fun x x_1 x_2 x_3 x_4 x_5 x_6 => True)
                  (fun x x_1 x_2 x_3 => True) r t ∧
                t.committed = Bool.false ∧ t.entry = entry ∧ t.after = arbitrary
'AspisRefine.State.Scope5.terminal_rejection_faithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_for_return_data_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.State.Scope5.failed_root_unchanged' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.State.Scope5.rejected_source_rollback_countermodel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
```

## AspisStateWriteLogs5 — STATE1-r5-writes-02

```text
@initializeWrites_simulation : ∀ {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  (created : pair_forest.InitializeCreatedV1) (master_image : Std.Array U8 384#usize)
  (lane_images : Slice (Std.Array U8 768#usize)) (log : List (Entry R)),
  Projects Prod.fst (initializeWrites accounts created master_image lane_images log)
    (pair_forest.write_initialize_accounts_v1 accounts created master_image lane_images)
'AspisRefine.State.Log5.initializeWrites_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@checkpointWrites_simulation : ∀ {R : Type} (checkpoint master : solana_account_info.AccountInfo)
  (checkpoint_data_len : Usize) (checkpoint_image : Std.Array U8 192#usize) (next_master_image : Std.Array U8 384#usize)
  (log : List (Entry R)),
  Projects Prod.fst (checkpointWrites checkpoint master checkpoint_data_len checkpoint_image next_master_image log)
    (pair_forest.write_checkpoint_accounts_v1 checkpoint master checkpoint_data_len checkpoint_image next_master_image)
'AspisRefine.State.Log5.checkpointWrites_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@depositWrites_simulation : ∀ {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  (writable_page_index : Usize) (created_page_data_len : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
  (inputs : pair_forest.DepositInputsV1) (log : List (Entry R)),
  Projects Prod.fst (depositWrites accounts writable_page_index created_page_data_len mode inputs log)
    (pair_forest.write_deposit_accounts_v1 accounts writable_page_index created_page_data_len mode inputs)
'AspisRefine.State.Log5.depositWrites_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.to_bytes,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```
