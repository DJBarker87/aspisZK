# STATE-RAW round 11 — F8 full statements, contracts and proofs

All new elaborated theorem signatures, expanded target predicates, actual source selection and SDK bytes boundary:

```text
def AspisRefine.State.RawSequence11.Interval11 : (pool : solana_pubkey.Pubkey) →
  (roots : List AspisRefine.Payment.Execution21) → (before after : AspisX2.PhysicalAccountState) → Prop :=
fun pool roots before after =>
  (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
        AspisRefine.State.RawDesign1.Recorded1 pool after key nf) ∧
    (∀ r ∈ roots,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Withdrawal1 pool r key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf) ∧
      (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
            ∀ r ∈ roots,
              ∀ (later : AspisRefine.State.RawDesign1.Nullifier1),
                AspisRefine.State.RawDesign1.Withdrawal1 pool r key later → False) ∧
        (∀ r ∈ roots,
            ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
              AspisRefine.State.RawDesign1.Withdrawal1 pool r key nf →
                AspisRefine.State.RawDesign1.Recorded1 pool r.post key nf) ∧
          List.Pairwise (AspisRefine.State.RawSequence11.NoReselect11 pool) roots
AspisRefine.State.RawSequence11.roots_induction11 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (roots : List AspisRefine.Payment.Execution21) (success : ∀ r ∈ roots, r.RootSuccess)
  (complete : ∀ r ∈ roots, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ r ∈ roots, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState) (thread : AspisRefine.Payment.Thread21 roots before after),
  AspisRefine.State.RawSequence11.Interval11 pool roots before after
AspisRefine.State.RawSequence11.committed_induction11 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSequence11.Interval11 pool (List.flatMap (fun t => t.1.instructions) ts) before after
AspisRefine.State.RawSequence11.f8_marker_safety11 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawDesign1.MarkerSafety1 pool ts ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Withdrawal1 pool r key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf
AspisRefine.State.RawSequence11.failed_interval11 : ∀ (pool : solana_pubkey.Pubkey)
  (t : AspisRefine.Payment.Transaction21) (atomic : AspisContracts.RuntimeAtomic6 t)
  (failed : t.committed = Bool.false), AspisRefine.State.RawSequence11.Interval11 pool [] t.before t.after
'AspisRefine.State.RawSequence11.empty_interval11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawSequence11.compose_interval11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawSequence11.root_interval11' depends on axioms: [propext,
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
'AspisRefine.State.RawSequence11.roots_induction11' depends on axioms: [propext,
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
'AspisRefine.State.RawSequence11.committed_induction11' depends on axioms: [propext,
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
'AspisRefine.State.RawSequence11.f8_marker_safety11' depends on axioms: [propext,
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
'AspisRefine.State.RawSequence11.failed_interval11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## Source and axiom ledger

### AspisStateRawSequence11.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSequence11.lean`, SHA256 `39e0c5ce02721366be074749526c618b1af2ee1f44b0f54b48f88a41b1c7ef80`, attempt `STATE-RAW-r11-AspisStateRawSequence11-1795001621322158000`.

Declarations: `root_step11` :79.

Compiled output / axiom audit:

```text
AspisRefine.State.RawSequence11.root_step11 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (root : AspisRefine.Payment.Execution21) (success : root.RootSuccess)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
  (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root),
  (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Recorded1 pool root.pre key nf →
        AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf) ∧
    ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Withdrawal1 pool root key nf →
        ¬AspisRefine.State.Occupied pool root.pre key ∧ AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf
'AspisRefine.State.RawSequence11.root_step11' depends on axioms: [propext,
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

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawPoolScope8
import AspisStateRawWithdrawal9
import AspisStateRawForeign10

/-! F8. The only evidence packages below contain primitive adopted rows and
source/runtime interpretations on the SAME raw root. Preservation, admission,
new records and positional uniqueness are derived outputs. No second carrier.
RR, privacy and deployment observation are outside this result. -/
noncomputable section
namespace AspisRefine.State.RawSequence11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
attribute [local instance] Classical.propDecidable

/-- Existential packaging of exactly F5's primitive interpretations/rows,
plus F6's SDK bytes row; no requested result is a field. -/
def PoolRows11 (pool system : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21) : Prop :=
  ∃ (_eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq),
  ∃ (_bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes),
  ∃ (_clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone),
  ∃ (_builders : AspisContracts.SdkInstructionBuilders.unseededWritable6),
  ∃ (_metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta),
  ∃ (_createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable),
  ∃ (_allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable),
  ∃ (_assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable),
  ∃ (_transfer : AspisContracts.SdkInstructionBuilders.transferWritable),
  ∃ (createExecute : SignedCopyOneSemantics),
  ∃ (_createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute),
  ∃ (u : InvocationPostState),
  ∃ (s : SignedInvocationPostState),
  ∃ (v : InvocationPostState),
  ∃ (w : WriteDataPostState),
  ∃ (_ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u),
  ∃ (_sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s),
  ∃ (_ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s),
  ∃ (_ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s),
  ∃ (_unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u),
  ∃ (_createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s),
  ∃ (_createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s),
  ∃ (VerifierAccepts : VerifierAcceptance),
  ∃ (response : InvocationSemantics),
  ∃ (_verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData (verifierInvocation VerifierAccepts response)),
  ∃ (_verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame (verifierInvocation VerifierAccepts response) v),
  ∃ (tokenExecute : SignedCopyTwoSemantics),
  ∃ (_tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute),
  ∃ (_tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s),
  ∃ (_writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w),
  ∃ (_borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref)),
  ∃ (_outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body)),
  ∃ (_faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body)),
  ∃ (_sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq),
  ∃ (_sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe),
  ∃ (_systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12),
  ∃ (_foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s),
  ∃ (_unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u),
  ∃ (_signedReadonly : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds)),
  ∃ (_verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v),
  ∃ (_systemId : solana_sdk_ids.system_program.id = .ok system),
  ∃ (_entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)),
  True

/-- Successful top-level roots use F5; all other reached scopes use F7.
No marker or endpoint property occurs in this definition. -/
def RootRows11 (pool system : solana_pubkey.Pubkey) : Execution21 → Prop
  | root@(.call ix accounts signers b a true body) =>
      if ix.program_id = pool then PoolRows11 pool system ix accounts signers b a body
      else RawForeign10.Rules10 pool ix.program_id root
  | _ => True

/-- F5 and F6 are applied, not assumed as root summaries. -/
theorem root_step11 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (root : Execution21) (success : root.RootSuccess)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
    (rows : RootRows11 pool system root) :
    (∀ key nf, Recorded1 pool root.pre key nf → Recorded1 pool root.post key nf) ∧
    (∀ key nf, Withdrawal1 pool root key nf →
      ¬ Occupied pool root.pre key ∧ Recorded1 pool root.post key nf) := by
  cases root with
  | atom b a => exact False.elim success
  | seq a b => exact False.elim success
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases success
    | true =>
      by_cases program : ix.program_id = pool
      · simp only [RootRows11,ite_eq_left program] at rows
        obtain ⟨eqRow,bytesRow,clone,builders,metas,createMeta,allocateMeta,assignMeta,transfer,createExecute,createBoundary,u,s,v,w,ur,sr,ownerFrame,ownerVisible,unsignedCopy,createFrame,createVisible,VerifierAccepts,response,verifierBoundary,verifierFrame,tokenExecute,tokenBoundary,tokenFrame,writeBoundary,borrow,outcome,faithful,sliceEq,sliceNe,systemBuilders,foreign,unsignedReadonly,signedReadonly,verifierReadonly,systemId,entryOwner,_⟩ := rows
        have scope := RawPool8.f5_same_frame8 eqRow clone builders metas createMeta allocateMeta assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible VerifierAccepts response verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow pool writes exec ix program accounts signers after body complete outcome faithful sliceEq sliceNe systemBuilders foreign unsignedReadonly signedReadonly verifierReadonly system distinct systemId entryOwner
        refine ⟨scope.2.1,?_⟩
        intro key nf withdrawal
        have admitted := RawAdmission9.withdrawal_selection9 eqRow bytesRow sliceEq pool ix accounts
          signers before after body outcome entryOwner borrow key nf withdrawal
        obtain ⟨_,tag,inputs,pub,layout,account,load,request,nfeq,plan,index,keyeq⟩ := withdrawal
        have nullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok nf := by
          rw [request]
          simpa only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier]
            using congrArg Result.ok nfeq
        have recorded := (scope.2.2 tag).2 inputs layout account nf load plan index nullifier
        rw [keyeq] at recorded
        exact ⟨admitted.1,recorded⟩
      · simp only [RootRows11,ite_eq_right program] at rows
        refine ⟨RawForeign10.f7_same_trace10 writes exec pool ix.program_id _ complete program rows,?_⟩
        intro key nf withdrawal
        exact False.elim (program withdrawal.1)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @root_step11
#print axioms root_step11
end AspisRefine.State.RawSequence11
end
```

### AspisStateRawInduction11.lean

Source `docs/research/future-version/lean/refine/AspisStateRawInduction11.lean`, SHA256 `0d29d8cfed5f9b223119f5db6c2692ec399864fe04df6319b4858a166d163ff3`, attempt `STATE-RAW-r11-AspisStateRawInduction11-1795001532091241000`.

Declarations: `empty_interval11` :32, `compose_interval11` :39, `root_interval11` :62, `roots_induction11` :84, `committed_induction11` :110, `f8_marker_safety11` :151, `failed_interval11` :175.

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSequence11

/-! F8 ordered roots and committed transactions. Interval11 is a derived
induction result, never an operational hypothesis of the principal theorem.
Its two composition premises are proved from primitive rows below. -/
noncomputable section
namespace AspisRefine.State.RawSequence11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1

/-- Positional relation in round 1, with arbitrary original/later nullifiers. -/
def NoReselect11 (pool : solana_pubkey.Pubkey) (earlier later : Execution21) : Prop :=
  ∀ key first second, Withdrawal1 pool earlier key first → Withdrawal1 pool later key second → False

/-- Outputs: incoming and newly recorded markers persist with their original
nullifiers; incoming records cannot be selected; each write is nonvacuous;
ordered positions never reselect a key. -/
def Interval11 (pool : solana_pubkey.Pubkey) (roots : List Execution21)
    (before after : PhysicalAccountState) : Prop :=
  (∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf) ∧
  (∀ r ∈ roots, ∀ key nf, Withdrawal1 pool r key nf → Recorded1 pool after key nf) ∧
  (∀ key nf, Recorded1 pool before key nf →
    ∀ r ∈ roots, ∀ later, Withdrawal1 pool r key later → False) ∧
  (∀ r ∈ roots, ∀ key nf, Withdrawal1 pool r key nf → Recorded1 pool r.post key nf) ∧
  roots.Pairwise (NoReselect11 pool)

/-- Empty intervals include preprocessing-only intervals. Only this helper
consumes a derived field-preservation implication; the operational theorem
discharges it with F1, reflexivity or adopted rollback. -/
theorem empty_interval11 (pool : solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (preserve : ∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf) :
    Interval11 pool [] before after := by
  exact ⟨preserve,by simp,by simp,by simp,List.Pairwise.nil⟩

/-- Pure composition of proved intervals, including the cross-position
contradiction. No runtime interpretation or new trace is constructed. -/
theorem compose_interval11 (pool : solana_pubkey.Pubkey) (xs ys : List Execution21)
    (a b c : PhysicalAccountState) (left : Interval11 pool xs a b)
    (right : Interval11 pool ys b c) : Interval11 pool (xs ++ ys) a c := by
  refine ⟨fun key nf h => right.1 key nf (left.1 key nf h),?_,?_,?_,?_⟩
  · intro r member key nf withdrawal
    rcases List.mem_append.mp member with first | later
    · exact right.1 key nf (left.2.1 r first key nf withdrawal)
    · exact right.2.1 r later key nf withdrawal
  · intro key nf marker r member later withdrawal
    rcases List.mem_append.mp member with first | last
    · exact left.2.2.1 key nf marker r first later withdrawal
    · exact right.2.2.1 key nf (left.1 key nf marker) r last later withdrawal
  · intro r member key nf withdrawal
    rcases List.mem_append.mp member with first | last
    · exact left.2.2.2.1 r first key nf withdrawal
    · exact right.2.2.2.1 r last key nf withdrawal
  · apply List.pairwise_append.mpr
    refine ⟨left.2.2.2.2,right.2.2.2.2,?_⟩
    intro earlier he later hl key first second hw₁ hw₂
    exact right.2.2.1 key first (left.2.1 earlier he key first hw₁) later hl second hw₂

/-- The root step's admission excludes a marker that is already recorded.
This is F6's no-recreation contradiction, not an assumed freshness field. -/
theorem root_interval11 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (r : Execution21) (success : r.RootSuccess)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : RootRows11 pool system r) : Interval11 pool [r] r.pre r.post := by
  have step := root_step11 writes exec pool system distinct r success complete rows
  refine ⟨step.1,?_,?_,?_,by simp⟩
  · intro x hx key nf hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key nf hw).2
  · intro key nf marker x hx later hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key later hw).1 marker.1
  · intro x hx key nf hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key nf hw).2

/-- Structural induction over ordered raw roots, retaining every original
nullifier at the interval endpoint and all positional cross-root exclusions. -/
theorem roots_induction11 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (roots : List Execution21)
    (success : ∀ r ∈ roots, r.RootSuccess)
    (complete : ∀ r ∈ roots, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ r ∈ roots, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Thread21 roots before after) :
    Interval11 pool roots before after := by
  induction roots generalizing before after with
  | nil =>
    cases thread
    exact empty_interval11 pool _ _ (fun _ _ h => h)
  | cons r rs ih =>
    cases thread with
    | cons _ _ _ _ first tail =>
      have one := root_interval11 writes exec pool system distinct r
        (success r List.mem_cons_self) (complete r List.mem_cons_self) (rows r List.mem_cons_self)
      rw [first] at one
      have rest := ih (fun x hx => success x (List.mem_cons_of_mem _ hx))
        (fun x hx => complete x (List.mem_cons_of_mem _ hx))
        (fun x hx => rows x (List.mem_cons_of_mem _ hx)) r.post after tail
      exact compose_interval11 pool [r] rs before r.post after one rest

/-- The existing committed_sequence13 / VAULT-CONS domain. No Root13
observation is transported into a source call; only its existing success,
root order, preprocessing and transaction endpoints are projected. -/
theorem committed_induction11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    Interval11 pool (ts.flatMap (fun t => t.1.instructions)) before after := by
  induction ts generalizing before after with
  | nil =>
    change before = after at thread
    subst after
    exact empty_interval11 pool _ _ (fun _ _ h => h)
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := thread
    obtain ⟨committed,roots,rootThread,evidence,preprocess⟩ := source t List.mem_cons_self
    have success : ∀ r ∈ t.1.instructions, r.RootSuccess := by
      intro r member
      rw [roots] at member
      obtain ⟨observed,hm,eq⟩ := List.mem_map.mp member
      subst r
      exact (evidence observed hm).2
    have pre := empty_interval11 pool t.1.before t.1.entry
      (fun key nf h => preprocessing_recorded1 pool system key t.1 nf preprocess distinct h)
    have one := roots_induction11 writes exec pool system distinct t.1.instructions success
      (complete t List.mem_cons_self) (rows t List.mem_cons_self) _ _ rootThread
    have endpoint : t.1.tentative = t.1.after := by simp [Transaction21.after,committed]
    rw [endpoint] at one
    have localResult := compose_interval11 pool [] t.1.instructions _ _ _ pre one
    simp only [List.nil_append] at localResult
    rw [first] at localResult
    have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
      (fun x hx => complete x (List.mem_cons_of_mem _ hx))
      (fun x hx => rows x (List.mem_cons_of_mem _ hx)) t.1.after after tail
    exact compose_interval11 pool t.1.instructions _ _ _ _ localResult rest

/-- F8: round 1's exact nonvacuous marker safety and positional Pairwise
conjunct, on arbitrary finite committed sequences with the adopted primitive
rows instantiated at the SAME complete raw roots. F9 is not used. -/
theorem f8_marker_safety11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    MarkerSafety1 pool ts ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf) := by
  have result := committed_induction11 writes exec pool system token mint pda vault initial distinct
    ts source complete rows before after thread
  have member : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      r ∈ ts.flatMap (fun t => t.1.instructions) := by
    intro t ht r hr
    exact List.mem_flatMap.mpr ⟨t,ht,hr⟩
  exact ⟨⟨fun t ht r hr => result.2.2.2.1 r (member t ht r hr),result.2.2.2.2⟩,
    fun t ht r hr => result.2.1 r (member t ht r hr)⟩

/-- Failed transactions do not contribute attempted Withdrawal1 roots to the
committed list. The separate ADOPTED atomic row preserves every prior record,
including its original nullifier, through an arbitrary failed transaction. -/
theorem failed_interval11 (pool : solana_pubkey.Pubkey) (t : Transaction21)
    (atomic : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
    Interval11 pool [] t.before t.after := by
  apply empty_interval11
  intro key nf marker
  exact (failed_recorded1 pool key t atomic failed nf).2 marker

set_option pp.fullNames true
set_option pp.piBinderNames true
#print Interval11
#check @roots_induction11
#check @committed_induction11
#check @f8_marker_safety11
#check @failed_interval11
#print axioms empty_interval11
#print axioms compose_interval11
#print axioms root_interval11
#print axioms roots_induction11
#print axioms committed_induction11
#print axioms f8_marker_safety11
#print axioms failed_interval11
end AspisRefine.State.RawSequence11
end
```

### AspisStateRawCommitted11.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCommitted11.lean`, SHA256 `6e3666659467f43cebd4692cb1362c7f0583ee5798dfeab26038988382a01041`, attempt `STATE-RAW-r11-AspisStateRawCommitted11-1795001578968762000`.

Declarations: `f8_from_domain11` :15, `attempts_induction11` :41.

Compiled output / axiom audit:

```text
AspisRefine.State.RawSequence11.f8_from_domain11 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda vault initial ts observations before
      after)
  (distinct : pool ≠ system)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r),
  AspisRefine.State.RawDesign1.MarkerSafety1 pool ts ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Withdrawal1 pool r key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf
AspisRefine.State.RawSequence11.attempts_induction11 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts,
      t.1.committed = Bool.true →
        AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete :
    ∀ t ∈ ts,
      t.1.committed = Bool.true →
        ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows :
    ∀ t ∈ ts,
      t.1.committed = Bool.true → ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (atomic : ∀ t ∈ ts, t.1.committed = Bool.false → AspisContracts.RuntimeAtomic6 t.1)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSequence11.Interval11 pool (AspisRefine.State.RawSequence11.committedRoots11 ts) before after
'AspisRefine.State.RawSequence11.f8_from_domain11' depends on axioms: [propext,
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
'AspisRefine.State.RawSequence11.attempts_induction11' depends on axioms: [propext,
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

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawInduction11

/-! F8 on the exact round-1 domain; failed attempts may also be inserted in
the physical sequence. All roots remain the original Execution21 values. -/
noncomputable section
namespace AspisRefine.State.RawSequence11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1

/-- Exact round-1 domain specialization. Primitive row instances and F2's
Pool/System distinction are the retained physical application obligations.
No assumption of marker preservation or no-reselection is introduced. -/
theorem f8_from_domain11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1)
    (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda vault initial ts observations before after)
    (distinct : pool ≠ system)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r) :
    MarkerSafety1 pool ts ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf) := by
  obtain ⟨_,_,_,source,_,thread,_,complete⟩ := domain
  exact f8_marker_safety11 writes exec pool system token mint pda vault initial distinct ts
    source complete rows before after thread

/-- Ordered effective roots select the original instructions only when the
transaction commits. Attempted roots of a rolled-back transaction contribute
no committed withdrawal; the physical sequence still includes that attempt. -/
def committedRoots11 (ts : List ObservedTransaction13) : List Execution21 :=
  ts.flatMap (fun t => if t.1.committed then t.1.instructions else [])

/-- Sequence induction including arbitrary failed transactions between
committed ones. Atomicity is consumed ONLY in the failed branch. Successful
branches reuse the existing committed_sequence13 domain and F1/F5/F6/F7.
This proves preservation and positional no-reselection across failures rather
than merely stating a standalone rollback lemma. -/
theorem attempts_induction11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, t.1.committed = true →
      CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      RootRows11 pool system r)
    (atomic : ∀ t ∈ ts, t.1.committed = false → AspisContracts.RuntimeAtomic6 t.1)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    Interval11 pool (committedRoots11 ts) before after := by
  induction ts generalizing before after with
  | nil =>
    change before = after at thread
    subst after
    exact empty_interval11 pool _ _ (fun _ _ h => h)
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := thread
    have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
      (fun x hx => complete x (List.mem_cons_of_mem _ hx))
      (fun x hx => rows x (List.mem_cons_of_mem _ hx))
      (fun x hx => atomic x (List.mem_cons_of_mem _ hx)) t.1.after after tail
    cases committed : t.1.committed with
    | false =>
      have one := failed_interval11 pool t.1 (atomic t List.mem_cons_self committed) committed
      rw [first] at one
      have result := compose_interval11 pool [] (committedRoots11 ts) before t.1.after after one rest
      simpa only [committedRoots11,List.flatMap_cons,committed,Bool.false_eq_true,ite_false,
        List.nil_append] using result
    | true =>
      have one := committed_induction11 writes exec pool system token mint pda vault initial distinct [t]
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact source t List.mem_cons_self committed)
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact complete t List.mem_cons_self committed)
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact rows t List.mem_cons_self committed)
        before t.1.after ⟨first,rfl⟩
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at one
      have result := compose_interval11 pool t.1.instructions (committedRoots11 ts)
        before t.1.after after one rest
      simpa only [committedRoots11,List.flatMap_cons,committed,ite_true] using result

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @f8_from_domain11
#check @attempts_induction11
#print axioms f8_from_domain11
#print axioms attempts_induction11
end AspisRefine.State.RawSequence11
end
```
