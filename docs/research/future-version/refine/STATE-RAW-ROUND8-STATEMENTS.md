# STATE-RAW round 8 — F5 full statements, contracts and proofs

All new elaborated theorem signatures, expanded target predicates, EntryOwner and AllWriteBounds9:

```text
@AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_owner_and_account_v1 : ∀ {R : Type}
  (key : solana_pubkey.Pubkey) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R)) (payer : AspisX2.solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey) (account system_program_account : AspisX2.solana_account_info.AccountInfo)
  (exact_bytes : Aeneas.Std.Usize) (owner : solana_pubkey.Pubkey)
  (signer_seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (answer :
    Aeneas.Std.core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_owner_and_account_v1 (AspisRefine.Pool.Logged28.logged inst) runtime
        payer payer_owner account system_program_account exact_bytes owner signer_seeds =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_owner_and_account_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (payer account system_program_account : AspisX2.solana_account_info.AccountInfo) (exact_bytes : Aeneas.Std.Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (answer : Aeneas.Std.core.result.Result AspisX2.account_write.AccountCopyV1 AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_v1 (AspisRefine.Pool.Logged28.logged inst) runtime payer account
        system_program_account exact_bytes owner signer_seeds =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_with_seed_copy_with_rent_v1 : ∀ {R : Type}
  (key : solana_pubkey.Pubkey) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (payer account base : AspisX2.solana_account_info.AccountInfo) (seed : Aeneas.Std.Str)
  (system_program_account : AspisX2.solana_account_info.AccountInfo) (exact_bytes : Aeneas.Std.Usize)
  (owner : solana_pubkey.Pubkey) (base_signer_seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (rent : AspisX2.solana_rent.Rent)
  (answer : Aeneas.Std.core.result.Result AspisX2.account_write.AccountCopyV1 AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.processor.create_or_allocate_with_seed_copy_with_rent_v1 (AspisRefine.Pool.Logged28.logged inst) runtime
        payer account base seed system_program_account exact_bytes owner base_signer_seeds rent =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_with_seed_copy_with_rent_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_lane_if_needed_v1 : ∀ {R : Type}
  (key : solana_pubkey.Pubkey) (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (plan : AspisX2.pair_forest.InitializePlanV1)
  (lane : Aeneas.Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey)
  (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (answer :
    Aeneas.Std.core.result.Result (Option solana_pubkey.Pubkey × Option AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.create_initialize_lane_if_needed_v1 (AspisRefine.Pool.Logged28.logged inst) program_id accounts
        plan lane payer_owner_after_creation runtime =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_lane_if_needed_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@AspisRefine.State.RawCpi8.safe_pair_forest_create_checkpoint_account_if_needed_v1 : ∀ {R : Type}
  (key : solana_pubkey.Pubkey) (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (planned : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1)
  (preparation : AspisX2.processor.FreshPdaPreparationV1) (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (answer :
    Aeneas.Std.core.result.Result (Option AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.create_checkpoint_account_if_needed_v1 (AspisRefine.Pool.Logged28.logged inst) program_id
        accounts planned preparation runtime =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_create_checkpoint_account_if_needed_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@AspisRefine.State.RawCpi8.safe_pair_forest_prepare_deposit_writable_page_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane_account current_page : AspisX2.solana_account_info.AccountInfo)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (rent : AspisX2.solana_rent.Rent)
  (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (answer :
    Aeneas.Std.core.result.Result (Aeneas.Std.Usize × Option Aeneas.Std.Usize)
      AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.prepare_deposit_writable_page_v1 (AspisRefine.Pool.Logged28.logged inst) program_id accounts
        lane_account current_page mode rent runtime =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_prepare_deposit_writable_page_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.safe_processor_create_pair_forest_nullifier_marker_if_needed_v1 : ∀ {R : Type}
  (key : solana_pubkey.Pubkey) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R)) (program_id : solana_pubkey.Pubkey)
  (master_account : AspisX2.solana_account_info.AccountInfo)
  (master_signer_seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (marker_account payer system_program_account : AspisX2.solana_account_info.AccountInfo)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1) (rent : AspisX2.solana_rent.Rent)
  (answer :
    Aeneas.Std.core.result.Result (AspisX2.nullifier.PlannedPairForestNullifierMarkerV1 × Option Aeneas.Std.Usize)
      AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 (AspisRefine.Pool.Logged28.logged inst) runtime
        program_id master_account master_signer_seeds marker_account payer system_program_account planned rent =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_pair_forest_nullifier_marker_if_needed_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.safe_pair_forest_prepare_terminal_marker_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (rent : AspisX2.solana_rent.Rent) (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (answer :
    Aeneas.Std.core.result.Result
      (AspisX2.pair_forest.PairForestSpendLayoutV1 ×
        AspisX2.nullifier.PlannedPairForestNullifierMarkerV1 ×
          Option AspisX2.vault.LegacyWithdrawalTransferPlanV1 × Option Aeneas.Std.Usize)
      AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.prepare_terminal_marker_v1 (AspisRefine.Pool.Logged28.logged inst) program_id accounts inputs
        rent runtime =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_prepare_terminal_marker_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.safe_processor_initialize_vault_account : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (program_id pool : solana_pubkey.Pubkey)
  (mint vault_account token_program payer : AspisX2.solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey) (system_program_account : AspisX2.solana_account_info.AccountInfo)
  (preparation : AspisX2.processor.VaultPreparationV1)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.processor.initialize_vault_account (AspisRefine.Pool.Logged28.logged inst) runtime program_id pool mint
        vault_account token_program payer payer_owner system_program_account preparation =
      Aeneas.Std.Result.ok (answer, final))
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (apart : vault_account.key ≠ key)
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_initialize_vault_account' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_accounts_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (plan : AspisX2.pair_forest.InitializePlanV1)
  (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (answer :
    Aeneas.Std.core.result.Result AspisX2.pair_forest.InitializeCreatedV1 AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.create_initialize_accounts_v1 (AspisRefine.Pool.Logged28.logged inst) program_id accounts plan
        runtime =
      Aeneas.Std.Result.ok (answer, final))
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (apart :
    ∀ (account : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize 10#usize = Aeneas.Std.Result.ok account → account.key ≠ key)
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_accounts_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@AspisRefine.State.RawCpi8.good_append8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (a b : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.State.RawCpi8.GoodEntries8 key (a ++ b) ↔
    AspisRefine.State.RawCpi8.GoodEntries8 key a ∧ AspisRefine.State.RawCpi8.GoodEntries8 key b
'AspisRefine.State.RawCpi8.good_append8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.good_pool8 : ∀ {R : Type} (key : solana_pubkey.Pubkey) (r : R)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord R)) (h : AspisRefine.State.RawCpi8.GoodLog8 key (r, calls)),
  AspisRefine.State.RawCpi8.GoodEntries8 key (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
'AspisRefine.State.RawCpi8.good_pool8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.root_shape8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (a : AspisX2.solana_account_info.AccountInfo) (pw : AspisX2.pair_forest.RootPageWriteV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.rootWrites a pw initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out))
  (good : AspisRefine.State.RawCpi8.GoodEntries8 key initial), AspisRefine.State.RawCpi8.GoodEntries8 key out
'AspisRefine.State.RawCpi8.root_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.initialize_writes_shape8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (created : AspisX2.pair_forest.InitializeCreatedV1) (master : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (lanes : Aeneas.Std.Slice (Aeneas.Std.Array Aeneas.Std.U8 768#usize))
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.initializeWrites accounts created master lanes initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out))
  (good : AspisRefine.State.RawCpi8.GoodEntries8 key initial), AspisRefine.State.RawCpi8.GoodEntries8 key out
'AspisRefine.State.RawCpi8.initialize_writes_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.checkpoint_writes_shape8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (ca ma : AspisX2.solana_account_info.AccountInfo) (len : Aeneas.Std.Usize)
  (ci : Aeneas.Std.Array Aeneas.Std.U8 192#usize) (mi : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.checkpointWrites ca ma len ci mi initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out))
  (good : AspisRefine.State.RawCpi8.GoodEntries8 key initial), AspisRefine.State.RawCpi8.GoodEntries8 key out
'AspisRefine.State.RawCpi8.checkpoint_writes_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.deposit_writes_shape8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (index : Aeneas.Std.Usize)
  (created : Option Aeneas.Std.Usize) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (inputs : AspisX2.pair_forest.DepositInputsV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.depositWrites accounts index created mode inputs initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out))
  (good : AspisRefine.State.RawCpi8.GoodEntries8 key initial), AspisRefine.State.RawCpi8.GoodEntries8 key out
'AspisRefine.State.RawCpi8.deposit_writes_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.initialize_shape8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.initializeTrace inst program accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out)),
  (∀ (a : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize 10#usize = Aeneas.Std.Result.ok a → a.key ≠ key) →
    AspisRefine.State.RawCpi8.GoodEntries8 key out
'AspisRefine.State.RawCpi8.initialize_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.checkpoint_shape8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.checkpointTrace inst program accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out)),
  AspisRefine.State.RawCpi8.GoodEntries8 key out
'AspisRefine.State.RawCpi8.checkpoint_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawCpi8.safe_pair_forest_settle_deposit_transfer_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (token_start : Aeneas.Std.Usize)
  (transfer_plan : AspisX2.vault.LegacyDepositTransferPlanV1)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.settle_deposit_transfer_v1 (AspisRefine.Pool.Logged28.logged inst) runtime accounts token_start
        transfer_plan =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime)
  (hplan : AspisRefine.State.RawCpi8.SafeIx8 key transfer_plan.instruction),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_settle_deposit_transfer_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.State.RawCpi8.deposit_shape8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun k => (before k).copied_data.deref)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.depositTrace inst program accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out)),
  AspisRefine.State.Fold8.ExistingMarker8 program before key → AspisRefine.State.RawCpi8.GoodEntries8 key out
'AspisRefine.State.RawCpi8.deposit_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
@AspisRefine.State.RawCpi8.append_good8 : ∀ {R A : Type} (key : solana_pubkey.Pubkey)
  (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R)) (call : Aeneas.Std.Result (A × R))
  (record : R → R → A → AspisRefine.Pool.Logged28.CallRecord R) (answer : A)
  (good :
    ∀ (before after : R) (answer : A),
      AspisRefine.State.RawCpi8.SafeIx8 key (AspisRefine.Pool.VaultConfig.instruction (record before after answer)))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial)
  (h : AspisRefine.Pool.Logged28.appendCall initial.1 initial.2 call record = Aeneas.Std.Result.ok (answer, final)),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.append_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.invoke_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (h : (AspisRefine.Pool.Logged28.logged inst).invoke initial ix infos = Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial) (hx : AspisRefine.State.RawCpi8.SafeIx8 key ix),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.invoke_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.invoke_signed_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)))
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (h :
    (AspisRefine.Pool.Logged28.logged inst).invoke_signed initial ix infos seeds = Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial) (hx : AspisRefine.State.RawCpi8.SafeIx8 key ix),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.invoke_signed_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.invoke_copy_v1_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (index : Aeneas.Std.Usize)
  (answer : Aeneas.Std.core.result.Result AspisX2.account_write.AccountCopyV1 AspisX2.solana_program_error.ProgramError)
  (h :
    (AspisRefine.Pool.Logged28.logged inst).invoke_copy_v1 initial ix infos index =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial) (hx : AspisRefine.State.RawCpi8.SafeIx8 key ix),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.invoke_copy_v1_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.invoke_copy_two_v1_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (first second : Aeneas.Std.Usize)
  (answer :
    Aeneas.Std.core.result.Result (AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (h :
    (AspisRefine.Pool.Logged28.logged inst).invoke_copy_two_v1 initial ix infos first second =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial) (hx : AspisRefine.State.RawCpi8.SafeIx8 key ix),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.invoke_copy_two_v1_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.invoke_signed_copy_v1_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (index : Aeneas.Std.Usize)
  (answer : Aeneas.Std.core.result.Result AspisX2.account_write.AccountCopyV1 AspisX2.solana_program_error.ProgramError)
  (h :
    (AspisRefine.Pool.Logged28.logged inst).invoke_signed_copy_v1 initial ix infos seeds index =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial) (hx : AspisRefine.State.RawCpi8.SafeIx8 key ix),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.invoke_signed_copy_v1_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.invoke_signed_copy_owner_and_account_v1_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)))
  (ownerIndex accountIndex : Aeneas.Std.Usize)
  (answer :
    Aeneas.Std.core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (h :
    (AspisRefine.Pool.Logged28.logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex
        accountIndex =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial) (hx : AspisRefine.State.RawCpi8.SafeIx8 key ix),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.invoke_signed_copy_owner_and_account_v1_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.invoke_signed_copy_two_v1_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (first second : Aeneas.Std.Usize)
  (answer :
    Aeneas.Std.core.result.Result (AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (h :
    (AspisRefine.Pool.Logged28.logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key initial) (hx : AspisRefine.State.RawCpi8.SafeIx8 key ix),
  AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.invoke_signed_copy_two_v1_good8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.safe_create_pda8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (runtime : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (payer : AspisX2.solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (account system_program_account : AspisX2.solana_account_info.AccountInfo) (exact_bytes : Aeneas.Std.Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.processor.create_or_allocate_pda_v1 (AspisRefine.Pool.Logged28.logged inst) runtime payer payer_owner
        account system_program_account exact_bytes owner signer_seeds =
      Aeneas.Std.Result.ok (answer, final))
  (hi : AspisRefine.State.RawCpi8.GoodLog8 key runtime), AspisRefine.State.RawCpi8.GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_create_pda8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@AspisRefine.State.RawCpi8.scope_of_good8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (log : List (AspisRefine.Pool.Combined30.Entry R)) (good : AspisRefine.State.RawCpi8.GoodEntries8 key log),
  AspisRefine.State.RawCpi8.GoodScope8 key log
'AspisRefine.State.RawCpi8.scope_of_good8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.scope_append8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (a b : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.State.RawCpi8.GoodScope8 key (a ++ b) ↔
    AspisRefine.State.RawCpi8.GoodScope8 key a ∧ AspisRefine.State.RawCpi8.GoodScope8 key b
'AspisRefine.State.RawCpi8.scope_append8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.scope_pool8 : ∀ {R : Type} (key : solana_pubkey.Pubkey) (r : R)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord R)) (h : AspisRefine.State.RawCpi8.GoodLog8 key (r, calls)),
  AspisRefine.State.RawCpi8.GoodScope8 key (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
'AspisRefine.State.RawCpi8.scope_pool8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
@AspisRefine.State.RawCpi8.scope_root8 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (a : AspisX2.solana_account_info.AccountInfo) (pw : AspisX2.pair_forest.RootPageWriteV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.rootWrites a pw initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out))
  (good : AspisRefine.State.RawCpi8.GoodScope8 key initial), AspisRefine.State.RawCpi8.GoodScope8 key out
'AspisRefine.State.RawCpi8.scope_root8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed]
AspisRefine.State.RawCpi8.terminal_scope8 : ∀ (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (entry : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun k => (entry k).copied_data.deref)
  (key program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  AspisRefine.State.Fold8.ExistingMarker8 program entry key → AspisRefine.State.RawCpi8.GoodScope8 key out
'AspisRefine.State.RawCpi8.terminal_scope8' depends on axioms: [propext,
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
AspisRefine.State.RawPool8.terminal_dispatch8 : ∀ (eq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (computed :
    AspisRefine.State.Log5.processTrace5 pool accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log))
  (tag : List.take 4 ↑data = [65#u8, 83#u8, 81#u8, 56#u8]),
  ∃ slot rent,
    AspisRefine.Pool.Combined30.run AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool accounts data slot rent () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), ()), log)
'AspisRefine.State.RawPool8.terminal_dispatch8' depends on axioms: [propext,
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
AspisRefine.State.RawMarker8.decode_wire8 : ∀ (ne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (p : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (hv :
    AspisX2.aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker p =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisX2.aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker
      (AspisRefine.State.RawMarker8.wire8 p).to_slice =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p)
'AspisRefine.State.RawMarker8.decode_wire8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
AspisRefine.State.RawMarker8.wire_nonzero8 : ∀
  (p : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1),
  AspisX2.history.page_bytes_are_zero (AspisRefine.State.RawMarker8.wire8 p).to_slice = Aeneas.Std.Result.ok Bool.false
'AspisRefine.State.RawMarker8.wire_nonzero8' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.State.RawMarker8.marker_codec8 : ∀ (ne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (p : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (encoded :
    AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker p =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok image)),
  AspisX2.aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker image.to_slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p) ∧
    AspisX2.history.page_bytes_are_zero image.to_slice = Aeneas.Std.Result.ok Bool.false
'AspisRefine.State.RawMarker8.marker_codec8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
AspisRefine.State.RawMarker8.new_endpoint8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  (VerifierAccepts : AspisRefine.Pool.VerifierAcceptance) (response : AspisX2.InvocationSemantics)
  (verifier : AspisX2.InvocationPostState)
  (verifierBoundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation VerifierAccepts response))
  (verifierFrame :
    AspisContracts.RuntimeCpi.poolInvokeFrame (AspisRefine.Pool.verifierInvocation VerifierAccepts response) verifier)
  (execute : AspisX2.SignedCopyTwoSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (frame : AspisContracts.RuntimeCpi.poolFrame execute signed) (writePost : AspisX2.WriteDataPostState)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost) (root : AspisRefine.Payment.Execution21)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (root.pre key).copied_data.deref)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (runtime after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out))
  (endpoint : root.post = AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost root.pre out)
  (success : root.RootSuccess) (entryOwner : AspisContracts.EntryOwner accounts root),
  ∃ inputs layout account nf,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
            AspisRefine.State.RawDesign1.Recorded1 program root.post account.key nf
'AspisRefine.State.RawMarker8.new_endpoint8' depends on axioms: [propext,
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
AspisRefine.State.RawMarker8.source_image8 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (hostOut : Unit) (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.terminalTrace
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts data slot rent
        r () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a, hostOut), out)),
  ∃ inputs layout ready plan created r1 verified host1 master image l1 l2 l3,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisRefine.Pool.Combined30.prepareTrace
            AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts inputs rent
            r [] =
          Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (layout, ready, plan, created), r1), l1) ∧
        AspisRefine.Pool.Combined30.verifyTrace pool accounts inputs layout slot () l1 =
            Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok verified, host1), l2) ∧
          AspisRefine.Pool.Combined30.settleTrace
                AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 r1 accounts master
                layout.token_start plan l2 =
              Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), l3) ∧
            AspisX2.nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready =
                Aeneas.Std.Result.ok image ∧
              AspisRefine.Pool.Combined30.terminalWrites accounts layout inputs.lane verified image created l3 =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)
'AspisRefine.State.RawMarker8.source_image8' depends on axioms: [propext,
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
AspisRefine.State.RawMarker8.run_image8 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  ∃ inputs layout ready plan created r1 verified host1 master image l1 l2 l3,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisRefine.Pool.Combined30.prepareTrace
            AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts inputs rent
            r [] =
          Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (layout, ready, plan, created), r1), l1) ∧
        AspisRefine.Pool.Combined30.verifyTrace pool accounts inputs layout slot () l1 =
            Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok verified, host1), l2) ∧
          AspisRefine.Pool.Combined30.settleTrace
                AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 r1 accounts master
                layout.token_start plan l2 =
              Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), l3) ∧
            AspisX2.nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready =
                Aeneas.Std.Result.ok image ∧
              AspisRefine.Pool.Combined30.terminalWrites accounts layout inputs.lane verified image created l3 =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)
'AspisRefine.State.RawMarker8.run_image8' depends on axioms: [propext,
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
@AspisRefine.State.RawMarker8.same_last8 : ∀ {α : Type} (p q : List α) (x y : α) (same : p ++ [x] = q ++ [y]), x = y
'AspisRefine.State.RawMarker8.same_last8' depends on axioms: [propext]
@AspisRefine.State.RawMarker8.writes_last8 : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.terminalWrites accounts layout lane verified image created initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ account prior,
    accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
      out =
          prior ++
            [AspisRefine.Pool.Combined30.Entry.WRITE account 0#usize
                AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES image.to_slice
                (Aeneas.Std.core.result.Result.Ok ())] ∧
        AspisX2.account_write.write_account_data_v1 account 0#usize
            AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES image.to_slice =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.State.RawMarker8.writes_last8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawMarker8.source_last8 : ∀ (w : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  ∃ inputs layout payload image account prior,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok payload.nullifier ∧
            AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok image) ∧
              out =
                  prior ++
                    [AspisRefine.Pool.Combined30.Entry.WRITE account 0#usize
                        AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                        image.to_slice (Aeneas.Std.core.result.Result.Ok ())] ∧
                AspisX2.account_write.write_account_data_v1 account 0#usize
                    AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                    image.to_slice =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.State.RawMarker8.source_last8' depends on axioms: [propext,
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
AspisRefine.State.RawMarker8.encode_validated8 : ∀
  (p : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (b : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (h :
    AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker p =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok b)),
  AspisX2.aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker p =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.State.RawMarker8.encode_validated8' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.State.RawMarker8.validated_digests8 : ∀
  (p : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (h :
    AspisX2.aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker p =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical p.nullifier = Aeneas.Std.Result.ok Bool.true ∧
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical p.retained_anchor_root =
      Aeneas.Std.Result.ok Bool.true
'AspisRefine.State.RawMarker8.validated_digests8' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.State.RawMarker8.encode_wire8 : ∀
  (p : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (hv :
    AspisX2.aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker p =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker p =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (AspisRefine.State.RawMarker8.wire8 p))
'AspisRefine.State.RawMarker8.encode_wire8' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.State.RawPool8.all_source_scope8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun k => (before k).copied_data.deref)
  (pool system : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (distinct : pool ≠ system)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (source :
    AspisRefine.Pool.VaultConfig.Write6.SourceLog
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts kind log)
  (key : solana_pubkey.Pubkey) (old : AspisRefine.State.Fold8.ExistingMarker8 pool before key),
  AspisRefine.State.RawCpi8.GoodScope8 key log
'AspisRefine.State.RawPool8.all_source_scope8' depends on axioms: [propext,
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
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawPool8.system_program_ne_pool8 : ∀
  (builders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12) (pool system : solana_pubkey.Pubkey)
  (id : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (distinct : pool ≠ system)
  (ix : AspisX2.solana_instruction.Instruction) (built : AspisRefine.Pool.VaultConfig.SystemBuilt ix),
  ix.program_id ≠ pool
'AspisRefine.State.RawPool8.system_program_ne_pool8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
@AspisRefine.State.RawPool8.cpi_fields8 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (readonly : AspisContracts.RuntimeCpi.poolReadonly8 u s)
  (builders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12) (pool system : solana_pubkey.Pubkey)
  (id : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (distinct : pool ≠ system)
  (before : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey) (owner : (before key).copied_owner = pool)
  (c : AspisRefine.Pool.Logged28.CallRecord R)
  (shape : AspisRefine.State.RawCpi8.SafeIx8 key (AspisRefine.Pool.VaultConfig.instruction c)),
  AspisX2.systemConfig5 (AspisRefine.Pool.Faithful31.poolEffect u s before c key) = AspisX2.systemConfig5 (before key)
'AspisRefine.State.RawPool8.cpi_fields8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
@AspisRefine.State.RawPool8.fold_fields8 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (readonly : AspisContracts.RuntimeCpi.poolReadonly8 u s) (verifier : AspisContracts.RuntimeCpi.readonly16 v)
  (write : AspisContracts.AccountWriteBoundary.poolWriteData w)
  (builders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12) (pool system : solana_pubkey.Pubkey)
  (id : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (distinct : pool ≠ system)
  (key : solana_pubkey.Pubkey) (log : List (AspisRefine.Pool.Combined30.Entry R))
  (shape : AspisRefine.State.RawCpi8.GoodScope8 key log)
  (excluded :
    ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
      (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
      (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
      AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key)
  (before : AspisX2.PhysicalAccountState) (bounds : AspisRefine.State.Fold9.AllWriteBounds9 u s v w before log)
  (owner : (before key).copied_owner = pool),
  AspisX2.systemConfig5 (AspisRefine.Pool.Faithful31.fold u s v w before log key) = AspisX2.systemConfig5 (before key)
'AspisRefine.State.RawPool8.fold_fields8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
AspisRefine.State.RawPool8.recorded_of_fields8 : ∀ (pool : solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey)
  (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (same : AspisX2.systemConfig5 (after key) = AspisX2.systemConfig5 (before key))
  (old : AspisRefine.State.RawDesign1.Recorded1 pool before key nf),
  AspisRefine.State.RawDesign1.Recorded1 pool after key nf
'AspisRefine.State.RawPool8.recorded_of_fields8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
AspisRefine.State.RawPool8.old_same_frame8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
  (invoke : AspisX2.InvocationSemantics)
  (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v) (tokenExecute : AspisX2.SignedCopyTwoSemantics)
  (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
  (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (ix : AspisX2.solana_instruction.Instruction)
  (program : ix.program_id = pool) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (complete :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (faithful :
    AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
  (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
  (signedReadonly :
    ∀ (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
      AspisContracts.RuntimeCpi.readonly16 fun ix infos => s ix infos seeds)
  (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v) (system : solana_pubkey.Pubkey)
  (poolDistinct : pool ≠ system) (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)),
  exec ix before = Option.some after ∧
    ∃ kind log,
      AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log) ∧
        AspisRefine.Pool.VaultConfig.Write6.SourceLog
            AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts kind log ∧
          after = AspisRefine.Pool.Faithful31.fold u s v w before log ∧
            ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
              AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
                AspisRefine.State.RawDesign1.Recorded1 pool after key nf
'AspisRefine.State.RawPool8.old_same_frame8' depends on axioms: [propext,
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
AspisRefine.State.RawPool8.f5_same_frame8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
  (VerifierAccepts : AspisRefine.Pool.VerifierAcceptance) (response : AspisX2.InvocationSemantics)
  (verifierBoundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation VerifierAccepts response))
  (verifierFrame :
    AspisContracts.RuntimeCpi.poolInvokeFrame (AspisRefine.Pool.verifierInvocation VerifierAccepts response) v)
  (tokenExecute : AspisX2.SignedCopyTwoSemantics)
  (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
  (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (ix : AspisX2.solana_instruction.Instruction)
  (program : ix.program_id = pool) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (complete :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (faithful :
    AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
  (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
  (signedReadonly :
    ∀ (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
      AspisContracts.RuntimeCpi.readonly16 fun ix infos => s ix infos seeds)
  (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v) (system : solana_pubkey.Pubkey)
  (poolDistinct : pool ≠ system) (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)),
  exec ix before = Option.some after ∧
    (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
        AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
          AspisRefine.State.RawDesign1.Recorded1 pool after key nf) ∧
      (List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8] →
        (∃ inputs layout account nf,
            AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
              AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal
                    inputs.hints =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
                accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
                  inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
                    AspisRefine.State.RawDesign1.Recorded1 pool after account.key nf) ∧
          ∀ (inputs : AspisX2.pair_forest.TerminalInputsV1) (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
            (account : AspisX2.solana_account_info.AccountInfo)
            (nf : Aeneas.Std.Array AspisX2.aspis_core.field.M31 8#usize),
            AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) →
              AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal
                    inputs.hints =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) →
                accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account →
                  inputs.request.public.nullifier = Aeneas.Std.Result.ok nf →
                    AspisRefine.State.RawDesign1.Recorded1 pool after account.key nf)
'AspisRefine.State.RawPool8.f5_same_frame8' depends on axioms: [propext,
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
AspisX2.readonly8_of_existing16 : ∀ (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState)
  (unsigned : AspisContracts.RuntimeCpi.readonly16 u)
  (signed :
    ∀ (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
      AspisContracts.RuntimeCpi.readonly16 fun ix infos => s ix infos seeds),
  AspisContracts.RuntimeCpi.poolReadonly8 u s
'AspisX2.readonly8_of_existing16' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
def AspisContracts.CoreArraySliceOps.poolSliceArrayEq : Prop :=
∀ {n : Aeneas.Std.Usize} (s : Aeneas.Std.Slice Aeneas.Std.U8) (a : Aeneas.Std.Array Aeneas.Std.U8 n),
  AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq Aeneas.Std.core.cmp.PartialEqU8 s a =
    Aeneas.Std.Result.ok (Decidable.decide (↑s = ↑a))
def AspisContracts.RuntimeCpi.poolReadonly8 : (u : AspisX2.InvocationPostState) →
  (s : AspisX2.SignedInvocationPostState) → Prop :=
fun u s =>
  (∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
      (before : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey),
      ¬AspisX2.instructionWritable ix key → u ix infos before key = before key) ∧
    ∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
      (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)))
      (before : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey),
      ¬AspisX2.instructionWritable ix key → s ix infos seeds before key = before key
def AspisRefine.State.RawDesign1.Recorded1 : (pool : solana_pubkey.Pubkey) →
  (state : AspisX2.PhysicalAccountState) →
    (key : solana_pubkey.Pubkey) → (nf : AspisRefine.State.RawDesign1.Nullifier1) → Prop :=
fun pool state key nf =>
  AspisRefine.State.Occupied pool state key ∧
    (↑(state key).copied_data.deref).length = 208 ∧
      ∃ payload,
        AspisX2.aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker (state key).copied_data.deref =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok payload) ∧
          payload.nullifier = nf
def AspisRefine.State.Fold8.ExistingMarker8 : (program : solana_pubkey.Pubkey) →
  (state : AspisX2.PhysicalAccountState) → (key : solana_pubkey.Pubkey) → Prop :=
fun program state key =>
  AspisRefine.State.Occupied program state key ∧
    (↑(state key).copied_data.deref).length = 208 ∧
      ∃ payload,
        AspisX2.aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker (state key).copied_data.deref =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok payload)
def AspisContracts.RuntimePoolOutcome3 : (pool : solana_pubkey.Pubkey) → AspisRefine.Payment.Execution21 → Prop :=
fun pool x =>
  match x with
  | AspisRefine.Payment.Execution21.call ix accounts signers before tentative success body =>
    ix.program_id = pool →
      success = Bool.true →
        AspisX2.processor.process_instruction pool accounts ix.data.slice =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
          ∃ log,
            AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log)
  | x => True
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
def AspisContracts.RuntimeCpi.readonly16 : (v : AspisX2.InvocationPostState) → Prop :=
fun v =>
  ∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
    (b : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey),
    ¬AspisX2.instructionWritable ix key → v ix infos b key = b key
def AspisContracts.RUNTIME_CUSTODY21.poolForeign12 : (u : AspisX2.InvocationPostState) →
  (s : AspisX2.SignedInvocationPostState) → Prop :=
fun u s =>
  ∀ (token : solana_pubkey.Pubkey) (ix : AspisX2.solana_instruction.Instruction) (before : AspisX2.PhysicalAccountState)
    (key : solana_pubkey.Pubkey),
    (before key).copied_owner = token →
      ix.program_id ≠ token →
        (∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
            AspisX2.systemConfig5 (u ix infos before key) = AspisX2.systemConfig5 (before key)) ∧
          ∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
            (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
            AspisX2.systemConfig5 (s ix infos seeds before key) = AspisX2.systemConfig5 (before key)
def AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12 : Prop :=
AspisContracts.SdkInstructionBuilders.poolCreateAccount ∧
  AspisContracts.SdkInstructionBuilders.poolTransfer ∧
    AspisContracts.SdkInstructionBuilders.poolAllocate ∧
      AspisContracts.SdkInstructionBuilders.poolAssign ∧
        AspisContracts.SdkInstructionBuilders.poolCreateAccountWithSeed ∧
          AspisContracts.SdkInstructionBuilders.poolAllocateWithSeed ∧
            AspisContracts.SdkInstructionBuilders.poolAssignWithSeed ∧
              AspisContracts.SdkConstant.poolSystemTokenDistinct
```

## Source and axiom ledger

### AspisStateRawCpiHelpers8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCpiHelpers8.lean`, SHA256 `adf7fd05882c2e082c1ecbdc35a586cfb92b242d73ec0f97133392f7e6510d39`, attempt `STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000`.

Declarations: `safe_processor_create_or_allocate_pda_copy_owner_and_account_v1` :10, `safe_processor_create_or_allocate_pda_copy_v1` :26, `safe_processor_create_or_allocate_with_seed_copy_with_rent_v1` :42, `safe_pair_forest_create_initialize_lane_if_needed_v1` :59, `safe_pair_forest_create_checkpoint_account_if_needed_v1` :75, `safe_pair_forest_prepare_deposit_writable_page_v1` :91, `safe_processor_create_pair_forest_nullifier_marker_if_needed_v1` :107, `safe_pair_forest_prepare_terminal_marker_v1` :123.

Compiled output / axiom audit:

```text
@safe_processor_create_or_allocate_pda_copy_owner_and_account_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey) (account system_program_account : solana_account_info.AccountInfo)
  (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
  (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer payer_owner account
        system_program_account exact_bytes owner signer_seeds =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_owner_and_account_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@safe_processor_create_or_allocate_pda_copy_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (runtime : R × List (CallRecord R))
  (payer account system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
  (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner
        signer_seeds =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@safe_processor_create_or_allocate_with_seed_copy_with_rent_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (runtime : R × List (CallRecord R))
  (payer account base : solana_account_info.AccountInfo) (seed : Str)
  (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize) (owner : solana_pubkey.Pubkey)
  (base_signer_seeds : Slice (Slice U8)) (rent : solana_rent.Rent)
  (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account base seed
        system_program_account exact_bytes owner base_signer_seeds rent =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_with_seed_copy_with_rent_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:70:6: warning: Unused tactic linter: `handler_good8` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:70:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@safe_pair_forest_create_initialize_lane_if_needed_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Usize)
  (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R))
  (answer :
    core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation
        runtime =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_lane_if_needed_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:86:6: warning: Unused tactic linter: `handler_good8` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:86:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@safe_pair_forest_create_checkpoint_account_if_needed_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
  (preparation : processor.FreshPdaPreparationV1) (runtime : R × List (CallRecord R))
  (answer : core.result.Result (Option account_write.AccountCopyV1) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_create_checkpoint_account_if_needed_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:102:6: warning: Unused tactic linter: `handler_good8` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:102:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@safe_pair_forest_prepare_deposit_writable_page_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (lane_account current_page : solana_account_info.AccountInfo)
  (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R))
  (answer : core.result.Result (Usize × Option Usize) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode rent
        runtime =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_prepare_deposit_writable_page_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:118:6: warning: Unused tactic linter: `handler_good8` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:118:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@safe_processor_create_pair_forest_nullifier_marker_if_needed_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey)
  (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice U8))
  (marker_account payer system_program_account : solana_account_info.AccountInfo)
  (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent)
  (answer :
    core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 × Option Usize) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime program_id master_account
        master_signer_seeds marker_account payer system_program_account planned rent =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_create_pair_forest_nullifier_marker_if_needed_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:136:6: warning: Unused tactic linter: `handler_good8` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiHelpers8-1794998292638367000/AspisStateRawCpiHelpers8.lean:136:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@safe_pair_forest_prepare_terminal_marker_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
  (runtime : R × List (CallRecord R))
  (answer :
    core.result.Result
      (pair_forest.PairForestSpendLayoutV1 ×
        nullifier.PlannedPairForestNullifierMarkerV1 × Option vault.LegacyWithdrawalTransferPlanV1 × Option Usize)
      solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent runtime =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_prepare_terminal_marker_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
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
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.bool.Bool.then_some,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawCpiSource8

namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28
open AspisRefine.Pool.VaultConfig

macro "handler_good8" : tactic => `(tactic|
  (repeat' first | assumption | source_chain8 | system_good8))

theorem safe_processor_create_or_allocate_pda_copy_owner_and_account_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result (solana_pubkey.Pubkey ×
    account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_or_allocate_pda_copy_owner_and_account_v1
#print axioms safe_processor_create_or_allocate_pda_copy_owner_and_account_v1

theorem safe_processor_create_or_allocate_pda_copy_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_or_allocate_pda_copy_v1
#print axioms safe_processor_create_or_allocate_pda_copy_v1

theorem safe_processor_create_or_allocate_with_seed_copy_with_rent_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (base : solana_account_info.AccountInfo) (seed : Str) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (base_signer_seeds : Slice (Slice Std.U8)) (rent : solana_rent.Rent) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account base seed system_program_account exact_bytes owner base_signer_seeds rent = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_or_allocate_with_seed_copy_with_rent_v1
#print axioms safe_processor_create_or_allocate_with_seed_copy_with_rent_v1


theorem safe_pair_forest_create_initialize_lane_if_needed_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R)) (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option
    account_write.AccountCopyV1)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_create_initialize_lane_if_needed_v1
#print axioms safe_pair_forest_create_initialize_lane_if_needed_v1

theorem safe_pair_forest_create_checkpoint_account_if_needed_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Option account_write.AccountCopyV1)
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms safe_pair_forest_create_checkpoint_account_if_needed_v1

theorem safe_pair_forest_prepare_deposit_writable_page_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (lane_account : solana_account_info.AccountInfo) (current_page : solana_account_info.AccountInfo) (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Std.Usize × (Option Std.Usize))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode rent runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_prepare_deposit_writable_page_v1
#print axioms safe_pair_forest_prepare_deposit_writable_page_v1

theorem safe_processor_create_pair_forest_nullifier_marker_if_needed_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice Std.U8)) (marker_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) (answer : core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 ×
    (Option Std.Usize)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime program_id master_account master_signer_seeds marker_account payer system_program_account planned rent = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_pair_forest_nullifier_marker_if_needed_v1
#print axioms safe_processor_create_pair_forest_nullifier_marker_if_needed_v1

theorem safe_pair_forest_prepare_terminal_marker_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × (Option
    vault.LegacyWithdrawalTransferPlanV1) × (Option Std.Usize))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_prepare_terminal_marker_v1
#print axioms safe_pair_forest_prepare_terminal_marker_v1
end AspisRefine.State.RawCpi8
```

### AspisStateRawCpiInitialize8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCpiInitialize8.lean`, SHA256 `f37d2e607928713817e1b61d486faca47142eaf70ce5a0e66b1d7bc24543ef06`, attempt `STATE-RAW-r8-AspisStateRawCpiInitialize8-1794998394910393000`.

Declarations: `safe_processor_initialize_vault_account` :6, `safe_pair_forest_create_initialize_accounts_v1` :33.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiInitialize8-1794998394910393000/AspisStateRawCpiInitialize8.lean:23:6: warning: Unused tactic linter: `(
  handler_good8
  all_goals
    apply Or.inr
    intro hw
    apply apart
    simpa [instructionWritable, alloc.slice.Slice.into_vec, Array.to_slice, Array.make] using hw)` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiInitialize8-1794998394910393000/AspisStateRawCpiInitialize8.lean:23:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@safe_processor_initialize_vault_account : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (runtime : R × List (CallRecord R)) (program_id pool : solana_pubkey.Pubkey)
  (mint vault_account token_program payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1)
  (answer : core.result.Result Unit solana_program_error.ProgramError) (final : R × List (CallRecord R)),
  processor.initialize_vault_account (logged inst) runtime program_id pool mint vault_account token_program payer
        payer_owner system_program_account preparation =
      Result.ok (answer, final) →
    AspisContracts.SdkInstructionBuilders.poolAccountMeta →
      vault_account.key ≠ key → GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_processor_initialize_vault_account' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiInitialize8-1794998394910393000/AspisStateRawCpiInitialize8.lean:46:52: warning: Unused tactic linter: `system_good8` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiInitialize8-1794998394910393000/AspisStateRawCpiInitialize8.lean:46:67: warning: Unused tactic linter: `exact metas` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiInitialize8-1794998394910393000/AspisStateRawCpiInitialize8.lean:47:6: warning: Unused tactic linter: `(repeat'
    first
    | assumption
    | source_chain8
    | system_good8
    | exact metas
    |
      (apply apart;
        simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using
          (by assumption :
            Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok _)))` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiInitialize8-1794998394910393000/AspisStateRawCpiInitialize8.lean:47:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@safe_pair_forest_create_initialize_accounts_v1 : ∀ {R : Type} (key : solana_pubkey.Pubkey)
  (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1)
  (runtime : R × List (CallRecord R))
  (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = Result.ok (answer, final) →
    AspisContracts.SdkInstructionBuilders.poolAccountMeta →
      (∀ (account : solana_account_info.AccountInfo),
          accounts.index_usize 10#usize = Result.ok account → account.key ≠ key) →
        GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_accounts_v1' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawCpiHelpers8
noncomputable section
namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30 Faithful31
open AspisRefine.Pool.VaultConfig
theorem safe_processor_initialize_vault_account {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (mint : solana_account_info.AccountInfo) (vault_account : solana_account_info.AccountInfo) (token_program : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_vault_account (logged inst) runtime program_id pool mint vault_account token_program payer payer_owner system_program_account preparation = .ok (answer,final))
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (apart : vault_account.key ≠ key) (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.initialize_vault_account at h
  simp only [metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8
       all_goals
         apply Or.inr
         intro hw
         apply apart
         simpa [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make] using hw)
    | (handler_good8
       all_goals
         apply Or.inr
         intro hw
         apply apart
         simpa [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make] using hw)

#check @safe_processor_initialize_vault_account
#print axioms safe_processor_initialize_vault_account

theorem safe_pair_forest_create_initialize_accounts_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result pair_forest.InitializeCreatedV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = .ok (answer,final))
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (apart : ∀ account, Slice.index_usize accounts 10#usize = .ok account → account.key ≠ key)
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he
       repeat' first | assumption | source_chain8 | system_good8 | exact metas | (apply apart; simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok _)))
    | (repeat' first | assumption | source_chain8 | system_good8 | exact metas | (apply apart; simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok _)))

#check @safe_pair_forest_create_initialize_accounts_v1
#print axioms safe_pair_forest_create_initialize_accounts_v1


end AspisRefine.State.RawCpi8
end
```

### AspisStateRawCpiShapes8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCpiShapes8.lean`, SHA256 `bad7258e592f9ec57c3f6a1a54348bb70a7d56f998da1420b9193474e4a33109`, attempt `STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000`.

Declarations: `good_append8` :18, `good_pool8` :22, `root_shape8` :41, `initialize_writes_shape8` :48, `checkpoint_writes_shape8` :56, `deposit_writes_shape8` :64, `initialize_shape8` :80, `checkpoint_shape8` :106, `safe_pair_forest_settle_deposit_transfer_v1` :129, `deposit_shape8` :142.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:73:4: warning: Unused tactic linter: `trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:97:19: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Result.ok.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:97:35: warning: This simp argument is unused:
  Result.ok.injEq

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:98:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:139:6: warning: Unused tactic linter: `handler_good8` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:139:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:159:19: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Result.ok.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:153:2: warning: Unused tactic linter: `all_goals trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:156:8: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiShapes8-1794998444946173000/AspisStateRawCpiShapes8.lean:160:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'AspisRefine.State.RawCpi8.good_append8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.State.RawCpi8.good_pool8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.State.RawCpi8.root_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.State.RawCpi8.initialize_writes_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawCpi8.checkpoint_writes_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawCpi8.deposit_writes_shape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.to_bytes,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawCpi8.initialize_shape8' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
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
'AspisRefine.State.RawCpi8.checkpoint_shape8' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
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
'AspisRefine.State.RawCpi8.deposit_shape8' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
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

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawCpiInitialize8

noncomputable section
namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig
open AspisRefine.State.Fold9

/-- Source-only shape: no verifier entry, and every Pool CPI has builder/tag
provenance. WRITEs are classified separately by round 6. -/
def GoodEntries8 {R : Type} (key : solana_pubkey.Pubkey) (log : List (Entry R)) : Prop :=
  ∀ e ∈ log, match e with
    | .pool c => SafeIx8 key (instruction c)
    | .WRITE _ _ _ _ _ => True
    | .verifier _ => False

theorem good_append8 {R : Type} (key : solana_pubkey.Pubkey) (a b : List (Entry R)) :
    GoodEntries8 key (a ++ b) ↔ GoodEntries8 key a ∧ GoodEntries8 key b := by
  simp only [GoodEntries8,List.mem_append,or_imp,forall_and]

theorem good_pool8 {R : Type} (key : solana_pubkey.Pubkey) (r : R) (calls : List (CallRecord R))
    (h : GoodLog8 key (r,calls)) : GoodEntries8 key (calls.map Entry.pool) := by
  intro e member
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  exact h c hc

macro "finish_write_shape8" key:ident h:ident good:ident : tactic => `(tactic|
  (trace_steps $h
   all_goals
     have he := Result.ok_injective $h
     try casesm* _ × _
     cases he
     try casesm* Unit
     subst_vars
     try simp only [List.append_assoc]
     first
     | exact $good
     | (apply (good_append8 $key _ _).mpr; exact ⟨$good,by simp [GoodEntries8]⟩)))

theorem root_shape8 {R : Type} (key : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites a pw initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals finish_write_shape8 key h good

theorem initialize_writes_shape8 {R : Type} (key : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  unfold initializeWrites write emit at h
  finish_write_shape8 key h good

theorem checkpoint_writes_shape8 {R : Type} (key : solana_pubkey.Pubkey) (ca ma : solana_account_info.AccountInfo)
    (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
    (initial out : List (Entry R))
    (h : checkpointWrites ca ma len ci mi initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  unfold checkpointWrites write emit at h
  finish_write_shape8 key h good

theorem deposit_writes_shape8 {R : Type} (key : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts index created mode inputs initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    apply root_shape8 key _ _ _ _ h
    apply (good_append8 key _ _).mpr
    exact ⟨good,by simp [GoodEntries8]⟩

/-- The three requested handlers, using their actual computed logs. AS8I here
acts on an already initialized selected vault; this is not its creation claim. -/
theorem initialize_shape8 {R : Type} (key : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    (∀ a, Slice.index_usize accounts 10#usize = .ok a → a.key ≠ key) →
    GoodEntries8 key out := by
  intro apart
  unfold initializeTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    subst_vars
    unfold create_initialize_accounts_v1Trace at *
    obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    apply initialize_writes_shape8 key _ _ _ _ _ _ (by assumption)
    rw [logEq]
    exact good_pool8 key _ calls (safe_pair_forest_create_initialize_accounts_v1 key inst _ _ _ _ _ _ source metas apart (by simp [GoodLog8]))

theorem checkpoint_shape8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries8 key out := by
  unfold checkpointTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    subst_vars
    unfold create_checkpoint_account_if_needed_v1Trace at *
    obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    apply checkpoint_writes_shape8 key _ _ _ _ _ _ _ (by assumption)
    rw [logEq]
    exact good_pool8 key _ calls (safe_pair_forest_create_checkpoint_account_if_needed_v1 key inst _ _ _ _ _ _ _ source (by simp [GoodLog8]))

theorem safe_pair_forest_settle_deposit_transfer_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo) (token_start : Std.Usize) (transfer_plan : vault.LegacyDepositTransferPlanV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_deposit_transfer_v1 (logged inst) runtime accounts token_start transfer_plan = .ok (answer,final))
    (hi : GoodLog8 key runtime) (hplan : SafeIx8 key transfer_plan.instruction) : GoodLog8 key final := by
  unfold pair_forest.settle_deposit_transfer_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8


theorem deposit_shape8 {R : Type} (key : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun k => (before k).copied_data.deref)) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    AspisRefine.State.Fold8.ExistingMarker8 program before key → GoodEntries8 key out := by
  intro old
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    subst_vars
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post,settle,postEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
    have pg := safe_pair_forest_prepare_deposit_writable_page_v1 key inst _ _ _ _ _ _ _ _ _ prepare (by simp [GoodLog8])
    have sg := safe_pair_forest_settle_deposit_transfer_v1 key inst _ _ _ _ _ _ settle (by simp [GoodLog8])
      (Or.inr (deposit_root_writable_exclusion9 metas before borrow _ _ _ _ _ _ (by assumption) key old))
    simp only [Prod.mk.injEq] at *
    repeat' casesm _ ∧ _
    subst_vars
    apply deposit_writes_shape8 key _ _ _ _ _ _ _ (by assumption)
    try simp only [List.nil_append]
    exact (good_append8 key _ _).mpr ⟨good_pool8 key _ pre pg,good_pool8 key _ post sg⟩

#print axioms good_append8
#print axioms good_pool8
#print axioms root_shape8
#print axioms initialize_writes_shape8
#print axioms checkpoint_writes_shape8
#print axioms deposit_writes_shape8
#print axioms initialize_shape8
#print axioms checkpoint_shape8
#print axioms deposit_shape8
end AspisRefine.State.RawCpi8
end
```

### AspisStateRawCpiSource8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCpiSource8.lean`, SHA256 `b9734e91f31d2c963dc8340c7c71cd21949ecc480de4100f0a6254649f3811fb`, attempt `STATE-RAW-r8-AspisStateRawCpiSource8-1795000017993699000`.

Declarations: `append_good8` :14, `invoke_good8` :29, `invoke_signed_good8` :40, `invoke_copy_v1_good8` :51, `invoke_copy_two_v1_good8` :62, `invoke_signed_copy_v1_good8` :73, `invoke_signed_copy_owner_and_account_v1_good8` :84, `invoke_signed_copy_two_v1_good8` :95, `safe_create_pda8` :203.

Compiled output / axiom audit:

```text
@safe_create_pda8 : ∀ {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (account system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
  (answer : core.result.Result Unit solana_program_error.ProgramError) (final : R × List (CallRecord R)),
  processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes
        owner signer_seeds =
      Result.ok (answer, final) →
    GoodLog8 key runtime → GoodLog8 key final
'AspisRefine.State.RawCpi8.safe_create_pda8' depends on axioms: [propext,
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
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawTargets7
import AspisVaultPoolEffects12

namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28
open AspisRefine.Pool.VaultConfig

def SafeIx8 (key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) : Prop :=
  SystemBuilt ix ∨ ¬ instructionWritable ix key

def GoodLog8 {R : Type} (key : solana_pubkey.Pubkey) (state : R × List (CallRecord R)) : Prop :=
  ∀ c ∈ state.2, SafeIx8 key (instruction c)

theorem append_good8 {R A : Type} (key : solana_pubkey.Pubkey)
    (initial final : R × List (CallRecord R)) (call : Result (A × R))
    (record : R → R → A → CallRecord R) (answer : A)
    (good : ∀ before after answer, SafeIx8 key (instruction (record before after answer)))
    (hi : GoodLog8 key initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer,final)) : GoodLog8 key final := by
  unfold appendCall at h
  obtain ⟨⟨a,s⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h
  intro c member
  rcases List.mem_append.mp member with old | new
  · exact hi c old
  · cases List.mem_singleton.mp new
    exact good _ _ _

theorem invoke_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos  = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_two_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_owner_and_account_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (ownerIndex accountIndex : Usize)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_two_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

open Lean Meta Elab Tactic in
elab "system_good8" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``SafeIx8 do throwError "not instruction safety"
  let ix := target.getAppArgs.back!
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let table := [(``solana_system_interface.instruction.create_account, ``SystemBuilt.create),
      (``solana_system_interface.instruction.transfer, ``SystemBuilt.transfer),
      (``solana_system_interface.instruction.allocate, ``SystemBuilt.allocate),
      (``solana_system_interface.instruction.assign, ``SystemBuilt.assign),
      (``solana_system_interface.instruction.create_account_with_seed, ``SystemBuilt.createSeed),
      (``solana_system_interface.instruction.allocate_with_seed, ``SystemBuilt.allocateSeed),
      (``solana_system_interface.instruction.assign_with_seed, ``SystemBuilt.assignSeed)]
    let some (_,ctor) := table.find? (fun x => lhs.isAppOf x.1) | continue
    unless ← isDefEq rhs.getAppArgs.back! ix do continue
    let built ← mkAppM ctor (lhs.getAppArgs ++ #[mkFVar d.fvarId])
    let some expanded ← unfoldDefinition? target | throwError "cannot unfold safety"
    let result := mkApp3 (mkConst ``Or.inl) expanded.getAppArgs[0]! expanded.getAppArgs[1]! built
    closeMainGoal `system_good8 result
    return
  throwError "no System builder equation"

open Lean Meta Elab Tactic in
elab "source_chain8" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOf ``GoodLog8 do throwError "not a log goal"
  let state := target.getAppArgs.back!
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let ret := rhs.getAppArgs.back!
    let mut args := lhs.getAppArgs
    let mut fn := lhs.getAppFn
    if let .proj _ index inst := fn then
      let names := #[``processor.PoolCpiRuntimeV1.invoke,
        ``processor.PoolCpiRuntimeV1.invoke_signed,
        ``processor.PoolCpiRuntimeV1.invoke_copy_v1,
        ``processor.PoolCpiRuntimeV1.invoke_copy_two_v1,
        ``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1,
        ``processor.PoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1,
        ``processor.PoolCpiRuntimeV1.invoke_signed_copy_two_v1]
      if index >= names.size then continue
      fn := mkConst names[index]!
      let rt := (← inferType inst).getAppArgs.back!
      args := #[rt,inst] ++ args
    let some f := fn.constName? | continue
    let table : List (Name × Name) := [
      (``processor.PoolCpiRuntimeV1.invoke, ``invoke_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed, ``invoke_signed_good8),
      (``processor.PoolCpiRuntimeV1.invoke_copy_v1, ``invoke_copy_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_copy_two_v1, ``invoke_copy_two_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1, ``invoke_signed_copy_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1, ``invoke_signed_copy_owner_and_account_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_two_v1, ``invoke_signed_copy_two_v1_good8)]
    let primitive := table.find? (fun x => x.1 == f)
    let generic := Name.str `AspisRefine.State.RawCpi8
      ("safe_" ++ (f.toString.replace "AspisX2." "").replace "." "_")
    let thm := match primitive with
      | some (_,theoremName) => theoremName
      | none => if f == ``processor.create_or_allocate_pda_v1 then
          `AspisRefine.State.RawCpi8.safe_create_pda8_placeholder else generic
    let thm := if thm == `AspisRefine.State.RawCpi8.safe_create_pda8_placeholder then
      `AspisRefine.State.RawCpi8.safe_create_pda8 else thm
    unless (← getEnv).contains thm do continue
    let saved ← saveState
    try
      let out ← mkAppM ``Prod.snd #[ret]
      unless ← isDefEq out state do saved.restore; continue
      let inst := args[1]!
      unless inst.isAppOf ``logged do
        saved.restore
        continue
      let original := inst.getAppArgs.back!
      let answer ← mkAppM ``Prod.fst #[ret]
      let proofArgs := match primitive with
        | some _ => #[original,args[2]!,out] ++ args.extract 3 args.size ++ #[answer,mkFVar d.fvarId]
        | none => #[original] ++ args.extract 2 args.size ++ #[answer,out,mkFVar d.fvarId]
      let proof ← mkAppM thm (#[target.getAppArgs[1]!] ++ proofArgs)
      let gs ← goal.apply proof
      replaceMainGoal gs
      return
    catch _ => saved.restore
  throwError "no source call returning this runtime"

macro "chain_good8" : tactic => `(tactic|
  (repeat' first | assumption | source_chain8 | system_good8))

theorem safe_create_pda8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog8 key runtime) : GoodLog8 key final := by
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    chain_good8

#check @safe_create_pda8
#print axioms safe_create_pda8
end AspisRefine.State.RawCpi8
```

### AspisStateRawCpiTerminal8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCpiTerminal8.lean`, SHA256 `9460f0e3d4c17ae89546908771e6398c3a39709c1fdd142a94684ebb7a357a15`, attempt `STATE-RAW-r8-AspisStateRawCpiTerminal8-1794998552175773000`.

Declarations: `scope_of_good8` :17, `scope_append8` :26, `scope_pool8` :30, `scope_root8` :33, `terminal_scope8` :48.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiTerminal8-1794998552175773000/AspisStateRawCpiTerminal8.lean:41:8: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiTerminal8-1794998552175773000/AspisStateRawCpiTerminal8.lean:44:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiTerminal8-1794998552175773000/AspisStateRawCpiTerminal8.lean:46:12: warning: Unused tactic linter: `exact good` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawCpiTerminal8-1794998552175773000/AspisStateRawCpiTerminal8.lean:105:15: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at hw

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.State.RawCpi8.scope_of_good8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.State.RawCpi8.scope_append8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.State.RawCpi8.scope_pool8' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.State.RawCpi8.scope_root8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.State.RawCpi8.terminal_scope8' depends on axioms: [propext,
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

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawCpiShapes8
import AspisVaultPoolSource16
noncomputable section
namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def GoodScope8 {R : Type} (key : solana_pubkey.Pubkey) (log : List (Entry R)) : Prop :=
  ∀ e ∈ log, match e with
    | .pool c => SafeIx8 key (instruction c)
    | .WRITE _ _ _ _ _ => True
    | .verifier (.invoke_for_return_data _ _ ix _ _) => ∀ k, ¬ instructionWritable ix k

theorem scope_of_good8 {R : Type} (key : solana_pubkey.Pubkey) (log : List (Entry R))
    (good : GoodEntries8 key log) : GoodScope8 key log := by
  intro e mem
  have h := good e mem
  cases e with
  | pool _ => exact h
  | WRITE _ _ _ _ _ => trivial
  | verifier c => exact False.elim h

theorem scope_append8 {R : Type} (key : solana_pubkey.Pubkey) (a b : List (Entry R)) :
    GoodScope8 key (a ++ b) ↔ GoodScope8 key a ∧ GoodScope8 key b := by
  simp only [GoodScope8,List.mem_append,or_imp,forall_and]

theorem scope_pool8 {R : Type} (key : solana_pubkey.Pubkey) (r : R) (calls : List (CallRecord R))
    (h : GoodLog8 key (r,calls)) : GoodScope8 key (calls.map Entry.pool) :=
  scope_of_good8 key _ (good_pool8 key r calls h)
theorem scope_root8 {R : Type} (key : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites a pw initial = .ok (.Ok (),out))
    (good : GoodScope8 key initial) : GoodScope8 key out := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    subst_vars
    try simp only [List.append_assoc]
    first | exact good | exact (scope_append8 key _ _).mpr ⟨good,by simp [GoodScope8]⟩

theorem terminal_scope8
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun k => (entry k).copied_data.deref))
    (key : solana_pubkey.Pubkey)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent r [] = .ok ((.Ok (),a),out)) :
    Fold8.ExistingMarker8 program entry key → GoodScope8 key out := by
  intro old
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,ready,plan,created,r1,verified,host1,master,image,l1,l2,l3,hp,hv,hs,hw⟩ :=
      terminal_stages solana program accounts data slot rent r _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    have pg : GoodScope8 key l1 := by
      rw [preEq]
      simp only [List.nil_append]
      exact scope_pool8 key _ pre (safe_pair_forest_prepare_terminal_marker_v1 key solana _ _ _ _ _ _ _ prepare (by simp [GoodLog8]))
    obtain ⟨master0,ma,payer,system,planned,hm,hma,hpayer,hsystem,hplan,hmake⟩ :=
      prepare_terminal_creation_exact (logged solana) program accounts inputs rent (r,[]) (r1,pre)
        layout ready plan created prepare
    obtain ⟨ix,infos,p,d,call,verEq,readonly⟩ := verifyTrace_readonly metas _ _ _ _ _ _ _ _ _ _ hv
    have vg : GoodScope8 key l2 := by
      rw [verEq]
      exact (scope_append8 key _ _).mpr ⟨pg,by simpa [GoodScope8] using readonly⟩
    have sg : GoodScope8 key l3 := by
      cases plan with
      | none =>
        unfold settleTrace at hs
        obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
        rw [settlement_none] at settled
        have equal := Result.ok_injective settled
        cases equal
        simpa [postEq] using vg
      | some plan =>
        unfold settleTrace at hs
        obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
        obtain ⟨ai,bytes,va,da,call,log⟩ := settlement_log solana _ _ [] post _ _ _ plan settled
        have safe : SafeIx8 key plan.instruction := Or.inr
          (withdrawal_root_writable_exclusion9 eqRow metas entry borrow program accounts master0 inputs.master
            inputs.request layout.token_start inputs.hints plan hplan key old)
        rw [postEq,log]
        apply (scope_append8 key _ _).mpr
        refine ⟨vg,?_⟩
        intro e mem
        simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
        subst e
        exact safe
    unfold terminalWrites write emit at hw
    simp only [bind_ok,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at hw
    trace_steps hw
    all_goals
      have he := Result.ok_injective hw
      try casesm* _ × _
      cases he
      try casesm* Unit
      simp_all only [Aeneas.Std.lift,Result.ok.injEq]
      subst_vars
      apply (scope_append8 key _ _).mpr
      refine ⟨?_,by simp [GoodScope8]⟩
      apply scope_root8 key _ _ _ _ (by assumption)
      exact (scope_append8 key _ _).mpr ⟨sg,by simp [GoodScope8]⟩


#print axioms scope_of_good8
#print axioms scope_append8
#print axioms scope_pool8
#print axioms scope_root8
#print axioms terminal_scope8
end AspisRefine.State.RawCpi8
end
```

### AspisStateRawDispatch8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawDispatch8.lean`, SHA256 `403fbe51e366a62894b41f647ee4f9039a8df42e0d9b4f6f67c115d0b0edcfd8`, attempt `STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000`.

Declarations: `terminal_dispatch8` :12.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:26:6: warning: This simp argument is unused:
  Slice.len

Hint: Omit it from the simp argument list.
  [apply] simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length,
    UScalar.le_equiv, len, tag, Array.to_slice, Array.make]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:26:29: warning: This simp argument is unused:
  UScalar.le_equiv

Hint: Omit it from the simp argument list.
  [apply] simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.len,
    Slice.length, len, tag, Array.to_slice, Array.make]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:34:21: warning: This simp argument is unused:
  plain

Hint: Omit it from the simp argument list.
  [apply] simp only [magic, StateT.bind, StateT.pure, bind_ok, eq] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:34:27: warning: This simp argument is unused:
  StateT.bind

Hint: Omit it from the simp argument list.
  [apply] simp only [magic, plain, StateT.pure, bind_ok, eq] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:34:39: warning: This simp argument is unused:
  StateT.pure

Hint: Omit it from the simp argument list.
  [apply] simp only [magic, plain, StateT.bind, bind_ok, eq] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:34:51: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [magic, plain, StateT.bind, StateT.pure, eq] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:35:41: warning: This simp argument is unused:
  Slice.from_val

Hint: Omit it from the simp argument list.
  [apply] simp only [Array.to_slice, Array.make, decide_true, decide_false, Bool.false_eq_true, ite_false,
    ite_true] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:35:56: warning: This simp argument is unused:
  decide_true

Hint: Omit it from the simp argument list.
  [apply] simp only [Array.to_slice, Array.make, Slice.from_val, decide_false, Bool.false_eq_true, ite_false,
    ite_true] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:35:68: warning: This simp argument is unused:
  decide_false

Hint: Omit it from the simp argument list.
  [apply] simp only [Array.to_slice, Array.make, Slice.from_val, decide_true, Bool.false_eq_true, ite_false,
    ite_true] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:35:81: warning: This simp argument is unused:
  Bool.false_eq_true

Hint: Omit it from the simp argument list.
  [apply] simp only [Array.to_slice, Array.make, Slice.from_val, decide_true, decide_false, ite_false,
    ite_true] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:36:6: warning: This simp argument is unused:
  ite_false

Hint: Omit it from the simp argument list.
  [apply] simp only [Array.to_slice, Array.make, Slice.from_val, decide_true, decide_false, Bool.false_eq_true,
    ite_true] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawDispatch8-1794999444946093000/AspisStateRawDispatch8.lean:36:16: warning: This simp argument is unused:
  ite_true

Hint: Omit it from the simp argument list.
  [apply] simp only [Array.to_slice, Array.make, Slice.from_val, decide_true, decide_false, Bool.false_eq_true,
    ite_false] at dispatch

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.State.RawPool8.terminal_dispatch8 : ∀ (eq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (computed :
    AspisRefine.State.Log5.processTrace5 pool accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log))
  (tag : List.take 4 ↑data = [65#u8, 83#u8, 81#u8, 56#u8]),
  ∃ slot rent,
    AspisRefine.Pool.Combined30.run solana pool accounts data slot rent () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), ()), log)
'AspisRefine.State.RawPool8.terminal_dispatch8' depends on axioms: [propext,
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
import AspisStateRawPoolOld8
import CoreArraySliceOps_poolSliceArrayEq

noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Actual ASQ8 bytes select the actual terminal computation on the SAME
raw data/accounts. No handler-success input or observation carrier is added. -/
theorem terminal_dispatch8 (eq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 pool accounts data [] = .ok (.Ok (),log))
    (tag : data.val.take 4 = [65#u8,83#u8,81#u8,56#u8]) :
    ∃ slot rent, run solana pool accounts data slot rent () [] = .ok ((.Ok (),()),log) := by
  unfold AspisContracts.CoreArraySliceOps.poolSliceArrayEq at eq
  have len : 4 ≤ data.val.length := by
    have length := congrArg List.length tag
    simp only [List.length_take,List.length_cons,List.length_nil] at length
    omega
  have magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      data { «end» := 4#usize } = .ok (Array.to_slice (Array.make 4#usize [65#u8,83#u8,81#u8,56#u8])) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Slice.len,Slice.length,UScalar.le_equiv,len,tag,Array.to_slice,Array.make]
  unfold processTrace5 at computed
  trace_steps computed
  all_goals
    have he := Result.ok_injective computed
    cases he
    have dispatch : dispatchTrace5 pool accounts data [] = .ok (.Ok (.Ok ()),log) := by assumption
    unfold dispatchTrace5 at dispatch
    simp only [magic,plain,StateT.bind,StateT.pure,bind_ok,eq] at dispatch
    simp only [Array.to_slice,Array.make,Slice.from_val,decide_true,decide_false,Bool.false_eq_true,
      ite_false,ite_true] at dispatch
    trace_steps dispatch
    all_goals
      have he := Result.ok_injective dispatch
      try casesm* _ × _
      cases he
      try casesm* Unit
      exact ⟨_,_,by assumption⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_dispatch8
#print axioms terminal_dispatch8
end AspisRefine.State.RawPool8
end
```

### AspisStateRawMarkerCodec8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawMarkerCodec8.lean`, SHA256 `b30c324a6d1cf5613e61d25ff4a7b9f3f17f9ae1ec27ad8933a2d1cc132272c2`, attempt `STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000`.

Declarations: `decode_wire8` :9, `wire_nonzero8` :49, `marker_codec8` :54.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:29:78: warning: This simp argument is unused:
  hv

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize, List.slice, List.take_append,
    List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hnl, hal, hs,
    POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:31:6: warning: This simp argument is unused:
  aspis_statement.atomic_statement.unwrap_fixed_slice

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.default, liftFun2, core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne,
    core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, Slice.len, Slice.length, Slice.drop,
    Array.index_usize, List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep,
    hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC,
    POOL_V1_NULLIFIER_MARKER_VERSION, aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET, MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET,
    MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET, MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:32:49: warning: This simp argument is unused:
  core.cmp.PartialEq.ne.default

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, liftFun2, core.cmp.impls.PartialEqU8.eq,
    core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, Slice.len, Slice.length, Slice.drop,
    Array.index_usize, List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep,
    hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC,
    POOL_V1_NULLIFIER_MARKER_VERSION, aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET, MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET,
    MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET, MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:32:79: warning: This simp argument is unused:
  liftFun2

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize, List.slice, List.take_append,
    List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hnl, hal, hs,
    POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:33:6: warning: This simp argument is unused:
  core.cmp.impls.PartialEqU8.eq

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, Slice.len, Slice.length, Slice.drop,
    Array.index_usize, List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep,
    hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC,
    POOL_V1_NULLIFIER_MARKER_VERSION, aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET, MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET,
    MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET, MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:33:36: warning: This simp argument is unused:
  core.cmp.impls.PartialEqU8.ne

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, Slice.len, Slice.length, Slice.drop,
    Array.index_usize, List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep,
    hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC,
    POOL_V1_NULLIFIER_MARKER_VERSION, aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET, MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET,
    MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET, MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:34:6: warning: This simp argument is unused:
  core.array.Array.index

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize, List.slice, List.take_append,
    List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hnl, hal, hs,
    POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:34:29: warning: This simp argument is unused:
  core.ops.index.IndexSlice

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, Slice.len, Slice.length, Slice.drop,
    Array.index_usize, List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep,
    hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_MAGIC,
    POOL_V1_NULLIFIER_MARKER_VERSION, aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET, MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET,
    MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET, MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:37:55: warning: This simp argument is unused:
  Array.index_usize

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, List.slice, List.take_append, List.drop_append, List.take_take,
    List.append_assoc, hpool, hdep, hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:38:17: warning: This simp argument is unused:
  List.take_append

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize, List.slice, List.drop_append,
    List.take_take, List.append_assoc, hpool, hdep, hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:38:51: warning: This simp argument is unused:
  List.take_take

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, decode_pool_v1_nullifier_marker, wire8, tag8, hk, hv, ne, hn, ha, h208, h32,
    Slice.index_usize, core.result.Result.unwrap, u64_bytes_roundtrip, core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from, aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize, List.slice, List.take_append,
    List.drop_append, List.append_assoc, hpool, hdep, hp, hr, hnl, hal, hs, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, bind_ok, Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:46:42: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp_all [UScalar.ofNatCore]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerCodec8-1794999348256628000/AspisStateRawMarkerCodec8.lean:47:39: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp only [← hk, hv, bind_ok]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.State.RawMarker8.decode_wire8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.State.RawMarker8.wire_nonzero8' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawMarker8.marker_codec8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.CoreCmpPartialEqArray.ne]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawMarkerWire8

noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.nullifier_marker
open aspis_statement.pool_v1.historical_anchor

theorem decode_wire8 (ne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (p : PoolV1NullifierMarkerV1)
    (hv : validate_pool_v1_nullifier_marker p = .ok (.Ok ())) :
    decode_pool_v1_nullifier_marker (Array.to_slice (wire8 p)) = .ok (.Ok p) := by
  unfold AspisContracts.CoreArraySliceOps.poolSliceArrayNe at ne
  obtain ⟨hnc,hac⟩ := validated_digests8 p hv
  have hn := digest_codec_roundtrip p.nullifier hnc
  have ha := digest_codec_roundtrip p.retained_anchor_root hac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hp : p.verifier_profile.val.length = 32 := by have := p.verifier_profile.property; scalar_tac
  have hr : p.verifier_release.val.length = 32 := by have := p.verifier_release.property; scalar_tac
  have hnl : (digestEncoderBytes p.nullifier).val.length = 32 := by simp
  have hal : (digestEncoderBytes p.retained_anchor_root).val.length = 32 := by simp
  have hs : (core.num.U64.to_le_bytes p.retained_anchor_sequence).val.length = 8 := by simp [core.num.U64.to_le_bytes]
  have h208 (h : 208 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 208 h = 208#usize := by
    apply UScalar.val_eq_imp; rfl
  have h32 (h : 32 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 32 h = 32#usize := by
    apply UScalar.val_eq_imp; rfl
  cases hk : p.transition_kind <;>
    simp [-List.reduceReplicate,decode_pool_v1_nullifier_marker,wire8,tag8,hk,hv,ne,hn,ha,h208,h32,
      Slice.index_usize,core.result.Result.unwrap,u64_bytes_roundtrip,core.array.TryFromSharedArraySlice.try_from,core.array.TryFromArrayCopySlice.try_from,
      aspis_statement.atomic_statement.unwrap_fixed_slice,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,core.cmp.PartialEq.ne.default,liftFun2,
      core.cmp.impls.PartialEqU8.eq,core.cmp.impls.PartialEqU8.ne,
      core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Array.to_slice,Slice.len,Slice.length,Slice.drop,Array.index_usize,
      List.slice,List.take_append,List.drop_append,List.take_take,List.append_assoc,
      hpool,hdep,hp,hr,hnl,hal,hs,
      POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,POOL_V1_NULLIFIER_MARKER_MAGIC,POOL_V1_NULLIFIER_MARKER_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      MARKER_POOL_OFFSET,MARKER_DEPLOYMENT_DOMAIN_OFFSET,MARKER_NULLIFIER_OFFSET,
      MARKER_ANCHOR_SEQUENCE_OFFSET,MARKER_ANCHOR_ROOT_OFFSET,MARKER_PROFILE_OFFSET,MARKER_RELEASE_OFFSET,
      bind_ok,Aeneas.Std.lift]
  all_goals
    split <;> simp_all [UScalar.ofNatCore,core.result.Result.Insts.CoreOpsTry.branch]
  all_goals simp only [← hk,hv,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

theorem wire_nonzero8 (p : PoolV1NullifierMarkerV1) :
    history.page_bytes_are_zero (Array.to_slice (wire8 p)) = .ok false := by
  simp [-List.reduceReplicate,history.page_bytes_are_zero,wire8,Array.to_slice,Slice.len,Slice.length,
    core.slice.Slice.is_empty,Slice.index_usize]

theorem marker_codec8 (ne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (p : PoolV1NullifierMarkerV1) (image : Array U8 208#usize)
    (encoded : encode_pool_v1_nullifier_marker p = .ok (.Ok image)) :
    decode_pool_v1_nullifier_marker (Array.to_slice image) = .ok (.Ok p) ∧
    history.page_bytes_are_zero (Array.to_slice image) = .ok false := by
  have hv := encode_validated8 p image encoded
  have he := encode_wire8 p hv
  have same := core.result.Result.Ok.inj (Result.ok_injective (encoded.symm.trans he))
  rw [same]
  exact ⟨decode_wire8 ne p hv,wire_nonzero8 p⟩

#print axioms decode_wire8
#print axioms wire_nonzero8
#print axioms marker_codec8
end AspisRefine.State.RawMarker8
end
```

### AspisStateRawMarkerEndpoint8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawMarkerEndpoint8.lean`, SHA256 `0c7bc803fec299290bf6c627214d6988809dfe9a566b9df54287c140e3398785`, attempt `STATE-RAW-r8-AspisStateRawMarkerEndpoint8-1794999633582059000`.

Declarations: `new_endpoint8` :9.

Compiled output / axiom audit:

```text
AspisRefine.State.RawMarker8.new_endpoint8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  (VerifierAccepts : AspisRefine.Pool.VerifierAcceptance) (response : AspisX2.InvocationSemantics)
  (verifier : AspisX2.InvocationPostState)
  (verifierBoundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation VerifierAccepts response))
  (verifierFrame :
    AspisContracts.RuntimeCpi.poolInvokeFrame (AspisRefine.Pool.verifierInvocation VerifierAccepts response) verifier)
  (execute : AspisX2.SignedCopyTwoSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (frame : AspisContracts.RuntimeCpi.poolFrame execute signed) (writePost : AspisX2.WriteDataPostState)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost) (root : AspisRefine.Payment.Execution21)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (root.pre key).copied_data.deref)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (runtime after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run solana program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out))
  (endpoint : root.post = AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost root.pre out)
  (success : root.RootSuccess) (entryOwner : AspisContracts.EntryOwner accounts root),
  ∃ inputs layout account nf,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
            AspisRefine.State.RawDesign1.Recorded1 program root.post account.key nf
'AspisRefine.State.RawMarker8.new_endpoint8' depends on axioms: [propext,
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
```

Exact source, including every hypothesis and proof:

```lean
import AspisMarkerOwner35X21
import AspisStateRawMarkerSource8
import AspisStateRawMarkerCodec8
noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem new_endpoint8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out))
    (endpoint : root.post = fold unsigned signed verifier writePost root.pre out)
    (success : root.RootSuccess)
    (entryOwner : AspisContracts.EntryOwner accounts root) :
    ∃ inputs layout account nf,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf ∧ RawDesign1.Recorded1 program root.post account.key nf := by
  have faithful : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime
      unsigned signed verifier writePost root := by
    intro _ after log computation
    have same := Result.ok_injective (h.symm.trans computation)
    cases same
    exact endpoint
  obtain ⟨sizeLayout,sizeAccount,sizeImage,sizePrior,sizeIndex,sizeLog,preSize,postSize,not209,owned⟩ :=
    MarkerOwner35.root_marker_size eqRow clone metas createExecute createBoundary unsigned signed createVisible
      createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
      VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
      root borrow program accounts data slot rent runtime after out h faithful success entryOwner
  obtain ⟨inputs,layout,payload,image,account,prior,load,plan,index,nf,encoded,logLast,writeCall⟩ :=
    source_last8 writePost writeBoundary program accounts data slot rent runtime after out h
  have last := same_last8 sizePrior prior _ _ (sizeLog.symm.trans logLast)
  have fields : sizeAccount = account ∧ Array.to_slice sizeImage = Array.to_slice image := by
    simpa only [Entry.WRITE.injEq,true_and,and_true] using last
  obtain ⟨sameAccount,images⟩ := fields
  subst sizeAccount
  have sameImage : sizeImage = image := by
    apply Aeneas.Std.Array.ext
    simpa only [Array.to_slice,Slice.from_val] using congrArg Slice.val images
  subst sizeImage
  let predecessor := fold unsigned signed verifier writePost root.pre sizePrior
  have lastWrite := AspisRefine.State.marker_last_write writePost writeBoundary predecessor account image preSize writeCall
  have physical : root.post = writePost account 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) predecessor := by
    rw [endpoint,sizeLog]
    simp only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,predecessor]
  have bytes : (root.post account.key).copied_data.deref = Array.to_slice image := by
    apply Slice.ext
    rw [physical]
    simpa only [Array.to_slice,Slice.from_val] using lastWrite.2.2.1
  obtain ⟨decoded,nonzero⟩ := marker_codec8 sliceNe payload image encoded
  refine ⟨inputs,layout,account,payload.nullifier,load,plan,index,nf,⟨⟨owned.1,?_⟩,owned.2,payload,?_,rfl⟩⟩
  · rw [bytes]; exact nonzero
  · rw [bytes]; exact decoded

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @new_endpoint8
#print axioms new_endpoint8
end AspisRefine.State.RawMarker8
end
```

### AspisStateRawMarkerSource8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawMarkerSource8.lean`, SHA256 `c340bada1737f414432e0fb9324f9981c1d412e237f3236d7f65e190ebf9f94b`, attempt `STATE-RAW-r8-AspisStateRawMarkerSource8-1794999537544896000`.

Declarations: `source_image8` :13, `run_image8` :36, `same_last8` :58, `writes_last8` :63, `source_last8` :92.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerSource8-1794999537544896000/AspisStateRawMarkerSource8.lean:30:8: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerSource8-1794999537544896000/AspisStateRawMarkerSource8.lean:34:45: warning: Unused tactic linter: `rfl` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerSource8-1794999537544896000/AspisStateRawMarkerSource8.lean:34:45: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerSource8-1794999537544896000/AspisStateRawMarkerSource8.lean:77:77: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.State.RawMarker8.source_image8' depends on axioms: [propext,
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
'AspisRefine.State.RawMarker8.run_image8' depends on axioms: [propext,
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
'AspisRefine.State.RawMarker8.same_last8' depends on axioms: [propext]
'AspisRefine.State.RawMarker8.writes_last8' depends on axioms: [propext,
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
'AspisRefine.State.RawMarker8.source_last8' depends on axioms: [propext,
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

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawPoolOld8
import AspisStateMarkerPost

noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.State.MarkerFold33 AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Retains the image projection omitted by the older stage statement. This
is an emitted computation equation, not an image-correctness hypothesis. -/
theorem source_image8 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (hostOut : Unit) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : terminalTrace solana pool accounts data slot rent r () [] = .ok ((.Ok (),a,hostOut),out)) :
    ∃ inputs layout ready plan created r1 verified host1 master image l1 l2 l3,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      prepareTrace solana pool accounts inputs rent r [] = .ok ((.Ok (layout,ready,plan,created),r1),l1) ∧
      verifyTrace pool accounts inputs layout slot () l1 = .ok ((.Ok verified,host1),l2) ∧
      settleTrace solana r1 accounts master layout.token_start plan l2 = .ok ((.Ok (),a),l3) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
      terminalWrites accounts layout inputs.lane verified image created l3 = .ok (.Ok (),out) := by
  unfold terminalTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,
      by assumption,(by first | assumption | rfl),by assumption⟩

theorem run_image8 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent r [] = .ok ((.Ok (),a),out)) :
    ∃ inputs layout ready plan created r1 verified host1 master image l1 l2 l3,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      prepareTrace solana pool accounts inputs rent r [] = .ok ((.Ok (layout,ready,plan,created),r1),l1) ∧
      verifyTrace pool accounts inputs layout slot () l1 = .ok ((.Ok verified,host1),l2) ∧
      settleTrace solana r1 accounts master layout.token_start plan l2 = .ok ((.Ok (),a),l3) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
      terminalWrites accounts layout inputs.lane verified image created l3 = .ok (.Ok (),out) := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    exact source_image8 pool accounts data slot rent r _ _ _ (by assumption)

/-- Two final records in the SAME ordered source log are the same record.
No source-log/raw-child equality or second observation carrier is used. -/
theorem same_last8 {α : Type} (p q : List α) (x y : α)
    (same : p ++ [x] = q ++ [y]) : x = y := by
  have last := congrArg List.getLast? same
  simpa only [List.getLast?_append,List.getLast?_singleton,Option.or,Option.some.injEq] using last

theorem writes_last8 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    ∃ account prior, Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = prior ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] ∧
      account_write.write_account_data_v1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  unfold terminalWrites write emit at h
  simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,bind_ok] at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    exact ⟨_,_,by assumption,rfl,by assumption⟩

/-- Stronger source occurrence form of terminal_marker_last_write. It keeps
its source nullifier provenance while identifying the actual final log record
and the actual spend-layout planner. The older local-boundary theorem is
reused, not recompiled or treated as a raw occurrence linker. -/
theorem source_last8 (w : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent r [] = .ok ((.Ok (),a),out)) :
    ∃ inputs layout payload image account prior,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload = .ok (.Ok image) ∧
      out = prior ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] ∧
      account_write.write_account_data_v1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  have simulation := run_simulation solana pool accounts data slot rent r []
  unfold Projects at simulation
  rw [h] at simulation
  simp only [bind_ok] at simulation
  have plain : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent r = .ok (.Ok (),a) :=
    simulation.symm
  obtain ⟨inputs0,layout0,payload0,image0,account0,load0,null0,encode0,index0,write0,last0⟩ :=
    AspisRefine.State.terminal_marker_last_write w boundary pool accounts data slot rent r a plain
  obtain ⟨inputs,layout,ready,plan,created,r1,verified,host1,master,image,l1,l2,l3,
      load,prepare,verify,settle,projection,writes⟩ := run_image8 pool accounts data slot rent r a out h
  unfold prepareTrace at prepare
  obtain ⟨pre,hprep,logEq⟩ := collect_inv _ Entry.pool [] l1 _ r1 prepare
  obtain ⟨payload,hnull,hencode⟩ := AspisRefine.State.preparation_encodes_nullifier
    (logged solana) pool accounts inputs rent (r,[]) (r1,pre) layout ready plan created hprep
  have imageEq : ready.encoded_marker = image := Result.ok_injective projection
  rw [imageEq] at hencode
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (load0.symm.trans load))
  subst inputs0
  have nfEq : payload.nullifier = payload0.nullifier := Result.ok_injective (hnull.symm.trans null0)
  have actualNullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok payload.nullifier := by rw [nfEq]; exact null0
  have layoutSource := prepare_layout_call (logged solana) pool accounts inputs rent (r,[]) (r1,pre)
    layout ready plan created hprep
  obtain ⟨ma,prior,hma,logLast,writeMarker⟩ := writes_last8 accounts layout inputs.lane verified image created l3 out writes
  exact ⟨inputs,layout,payload,image,ma,prior,load,layoutSource,hma,actualNullifier,hencode,logLast,writeMarker⟩

#print axioms source_image8
#print axioms run_image8
#print axioms same_last8
#print axioms writes_last8
#print axioms source_last8
end AspisRefine.State.RawMarker8
end
```

### AspisStateRawMarkerWire8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawMarkerWire8.lean`, SHA256 `e533e6399d395e0c8acc6c3aa8427bb0abc285cae9d0dc8c0aa24bbf92f6b871`, attempt `STATE-RAW-r8-AspisStateRawMarkerWire8-1794998888031731000`.

Declarations: `encode_validated8` :28, `validated_digests8` :38, `encode_wire8` :60.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerWire8-1794998888031731000/AspisStateRawMarkerWire8.lean:72:29: warning: This simp argument is unused:
  aspis_core.field.M31.to_le_bytes

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, encode_pool_v1_nullifier_marker, hv, wire8, tag8, hk, digest_encoder_returns,
    array_take_length, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift, core.array.Array.index_mut,
    core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice, Array.to_slice,
    Array.from_slice, Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop, List.slice, List.setSlice!,
    List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hn, ha, hs,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, PoolV1TransitionKind.read_discriminant, read_discriminant, UScalar.cast, UScalar.tryMk,
    UScalar.tryMkOpt, Result.ofOption]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerWire8-1794998888031731000/AspisStateRawMarkerWire8.lean:72:62: warning: This simp argument is unused:
  array_take_length

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, encode_pool_v1_nullifier_marker, hv, wire8, tag8, hk, digest_encoder_returns,
    aspis_core.field.M31.to_le_bytes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice, Array.to_slice,
    Array.from_slice, Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop, List.slice, List.setSlice!,
    List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hn, ha, hs,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, PoolV1TransitionKind.read_discriminant, read_discriminant, UScalar.cast, UScalar.tryMk,
    UScalar.tryMkOpt, Result.ofOption]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerWire8-1794998888031731000/AspisStateRawMarkerWire8.lean:79:49: warning: This simp argument is unused:
  List.drop_append

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, encode_pool_v1_nullifier_marker, hv, wire8, tag8, hk, digest_encoder_returns,
    aspis_core.field.M31.to_le_bytes, array_take_length, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Aeneas.Std.lift, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice, Array.to_slice,
    Array.from_slice, Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop, List.slice, List.setSlice!,
    List.take_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hn, ha, hs,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, PoolV1TransitionKind.read_discriminant, read_discriminant, UScalar.cast, UScalar.tryMk,
    UScalar.tryMkOpt, Result.ofOption]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerWire8-1794998888031731000/AspisStateRawMarkerWire8.lean:84:76: warning: This simp argument is unused:
  UScalar.tryMk

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, encode_pool_v1_nullifier_marker, hv, wire8, tag8, hk, digest_encoder_returns,
    aspis_core.field.M31.to_le_bytes, array_take_length, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Aeneas.Std.lift, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice, Array.to_slice,
    Array.from_slice, Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop, List.slice, List.setSlice!,
    List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hn, ha, hs,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, PoolV1TransitionKind.read_discriminant, read_discriminant, UScalar.cast, UScalar.tryMkOpt,
    Result.ofOption]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerWire8-1794998888031731000/AspisStateRawMarkerWire8.lean:84:90: warning: This simp argument is unused:
  UScalar.tryMkOpt

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, encode_pool_v1_nullifier_marker, hv, wire8, tag8, hk, digest_encoder_returns,
    aspis_core.field.M31.to_le_bytes, array_take_length, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Aeneas.Std.lift, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice, Array.to_slice,
    Array.from_slice, Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop, List.slice, List.setSlice!,
    List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hn, ha, hs,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, PoolV1TransitionKind.read_discriminant, read_discriminant, UScalar.cast, UScalar.tryMk,
    Result.ofOption]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round8/STATE-RAW-r8-AspisStateRawMarkerWire8-1794998888031731000/AspisStateRawMarkerWire8.lean:84:107: warning: This simp argument is unused:
  Result.ofOption

Hint: Omit it from the simp argument list.
  [apply] simp [-List.reduceReplicate, encode_pool_v1_nullifier_marker, hv, wire8, tag8, hk, digest_encoder_returns,
    aspis_core.field.M31.to_le_bytes, array_take_length, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Aeneas.Std.lift, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice, Array.to_slice,
    Array.from_slice, Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop, List.slice, List.setSlice!,
    List.take_append, List.drop_append, List.take_take, List.append_assoc, hpool, hdep, hp, hr, hn, ha, hs,
    POOL_V1_NULLIFIER_MARKER_MAGIC, POOL_V1_NULLIFIER_MARKER_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, MARKER_POOL_OFFSET, MARKER_DEPLOYMENT_DOMAIN_OFFSET,
    MARKER_NULLIFIER_OFFSET, MARKER_ANCHOR_SEQUENCE_OFFSET, MARKER_ANCHOR_ROOT_OFFSET, MARKER_PROFILE_OFFSET,
    MARKER_RELEASE_OFFSET, PoolV1TransitionKind.read_discriminant, read_discriminant, UScalar.cast, UScalar.tryMk,
    UScalar.tryMkOpt]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.State.RawMarker8.encode_validated8' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawMarker8.validated_digests8' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawMarker8.encode_wire8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exact source, including every hypothesis and proof:

```lean
import AspisCombinedOrder30
import AspisPoolPaymentInverse
import AspisStateMarkerPost
import contracts.CoreArraySliceOps_poolSliceArrayNe

/-! Symbolic fixed-block marker codec. The 208-byte image is kept as eight
small blocks; no concrete digest, recurrence or large numeral is reduced. -/
noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.nullifier_marker
open aspis_statement.pool_v1.historical_anchor

def tag8 (kind : PoolV1TransitionKind) : U8 :=
  match kind with | .PrivateTransfer => 1#u8 | .Withdrawal => 2#u8

def wire8 (p : PoolV1NullifierMarkerV1) : Array U8 208#usize :=
  Array.from ([65#u8,83#u8,78#u8,77#u8,1#u8,tag8 p.transition_kind,1#u8,0#u8] ++
    p.pool.val ++ p.deployment_domain.val ++ (digestEncoderBytes p.nullifier).val ++
    (core.num.U64.to_le_bytes p.retained_anchor_sequence).val ++
    (digestEncoderBytes p.retained_anchor_root).val ++ p.verifier_profile.val ++ p.verifier_release.val)
    (by have := p.pool.property; have := p.deployment_domain.property
        have := p.verifier_profile.property; have := p.verifier_release.property
        have := (digestEncoderBytes p.nullifier).property
        have := (digestEncoderBytes p.retained_anchor_root).property
        simp_all [core.num.U64.to_le_bytes])

theorem encode_validated8 (p : PoolV1NullifierMarkerV1) (b : Array U8 208#usize)
    (h : encode_pool_v1_nullifier_marker p = .ok (.Ok b)) :
    validate_pool_v1_nullifier_marker p = .ok (.Ok ()) := by
  unfold encode_pool_v1_nullifier_marker at h
  obtain ⟨r,hv,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok u => cases u; exact hv
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem validated_digests8 (p : PoolV1NullifierMarkerV1)
    (h : validate_pool_v1_nullifier_marker p = .ok (.Ok ())) :
    aspis_statement.pool_v1.payment_relation.digest_is_canonical p.nullifier = .ok true ∧
    aspis_statement.pool_v1.payment_relation.digest_is_canonical p.retained_anchor_root = .ok true := by
  unfold validate_pool_v1_nullifier_marker at h
  obtain ⟨b0,h0,h⟩ := bind_ok_inv _ _ _ h
  cases b0 <;> simp at h
  obtain ⟨b1,h1,h⟩ := bind_ok_inv _ _ _ h
  cases b1 <;> simp at h
  obtain ⟨b2,h2,h⟩ := bind_ok_inv _ _ _ h
  cases b2 <;> simp at h
  obtain ⟨b3,h3,h⟩ := bind_ok_inv _ _ _ h
  cases b3 <;> simp at h
  obtain ⟨cap,hcap,h⟩ := bind_ok_inv _ _ _ h
  split at h
  · simp at h
  · obtain ⟨b4,h4,h⟩ := bind_ok_inv _ _ _ h
    cases b4 <;> simp at h
    obtain ⟨b5,h5,h⟩ := bind_ok_inv _ _ _ h
    cases b5 <;> simp at h
    exact ⟨h4,h5⟩

theorem encode_wire8 (p : PoolV1NullifierMarkerV1)
    (hv : validate_pool_v1_nullifier_marker p = .ok (.Ok ())) :
    encode_pool_v1_nullifier_marker p = .ok (.Ok (wire8 p)) := by
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hp : p.verifier_profile.val.length = 32 := by have := p.verifier_profile.property; scalar_tac
  have hr : p.verifier_release.val.length = 32 := by have := p.verifier_release.property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by simp
  have ha : (digestEncoderBytes p.retained_anchor_root).val.length = 32 := by simp
  have hs : (core.num.U64.to_le_bytes p.retained_anchor_sequence).val.length = 8 := by simp [core.num.U64.to_le_bytes]
  cases hk : p.transition_kind <;>
    simp [-List.reduceReplicate,encode_pool_v1_nullifier_marker,hv,wire8,tag8,hk,
      digest_encoder_returns,aspis_core.field.M31.to_le_bytes,array_take_length,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Aeneas.Std.lift,
      core.array.Array.index_mut,core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice,Array.to_slice,Array.from_slice,
      Array.update,Array.repeat,Slice.len,Slice.length,Slice.drop,
      List.slice,List.setSlice!,List.take_append,List.drop_append,List.take_take,List.append_assoc,
      hpool,hdep,hp,hr,hn,ha,hs,POOL_V1_NULLIFIER_MARKER_MAGIC,POOL_V1_NULLIFIER_MARKER_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      MARKER_POOL_OFFSET,MARKER_DEPLOYMENT_DOMAIN_OFFSET,MARKER_NULLIFIER_OFFSET,
      MARKER_ANCHOR_SEQUENCE_OFFSET,MARKER_ANCHOR_ROOT_OFFSET,MARKER_PROFILE_OFFSET,MARKER_RELEASE_OFFSET,
      PoolV1TransitionKind.read_discriminant,read_discriminant,UScalar.cast,UScalar.tryMk,UScalar.tryMkOpt,Result.ofOption]
    <;> simp only [List.take_of_length_le (by omega : p.pool.val.length ≤ 32),
      List.take_of_length_le (by omega : p.deployment_domain.val.length ≤ 32),
      List.take_of_length_le (by omega : (digestEncoderBytes p.nullifier).val.length ≤ 32),
      List.take_of_length_le (by omega : (core.num.U64.to_le_bytes p.retained_anchor_sequence).val.length ≤ 8),
      List.take_of_length_le (by omega : (digestEncoderBytes p.retained_anchor_root).val.length ≤ 32),
      List.take_of_length_le (by omega : p.verifier_profile.val.length ≤ 32),
      List.take_of_length_le (by omega : p.verifier_release.val.length ≤ 32)] <;> rfl

#print axioms encode_validated8
#print axioms validated_digests8
#print axioms encode_wire8
end AspisRefine.State.RawMarker8
end
```

### AspisStateRawPoolAudit8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawPoolAudit8.lean`, SHA256 `fff2dd145ee3793b6dd84fd666f62480cb7519d674a12e721c2d8f79c92a4c10`, attempt `STATE-RAW-r8-AspisStateRawPoolAudit8-1794999714230909000`.

Declarations: .

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawPoolScope8

/-! One new integration/axiom audit; imported accepted sources are not replayed. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_owner_and_account_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_owner_and_account_v1
#check @AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_v1
#check @AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_with_seed_copy_with_rent_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_with_seed_copy_with_rent_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_lane_if_needed_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_lane_if_needed_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_create_checkpoint_account_if_needed_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_prepare_deposit_writable_page_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_prepare_deposit_writable_page_v1
#check @AspisRefine.State.RawCpi8.safe_processor_create_pair_forest_nullifier_marker_if_needed_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_pair_forest_nullifier_marker_if_needed_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_prepare_terminal_marker_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_prepare_terminal_marker_v1
#check @AspisRefine.State.RawCpi8.safe_processor_initialize_vault_account
#print axioms AspisRefine.State.RawCpi8.safe_processor_initialize_vault_account
#check @AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_accounts_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_accounts_v1
#check @AspisRefine.State.RawCpi8.good_append8
#print axioms AspisRefine.State.RawCpi8.good_append8
#check @AspisRefine.State.RawCpi8.good_pool8
#print axioms AspisRefine.State.RawCpi8.good_pool8
#check @AspisRefine.State.RawCpi8.root_shape8
#print axioms AspisRefine.State.RawCpi8.root_shape8
#check @AspisRefine.State.RawCpi8.initialize_writes_shape8
#print axioms AspisRefine.State.RawCpi8.initialize_writes_shape8
#check @AspisRefine.State.RawCpi8.checkpoint_writes_shape8
#print axioms AspisRefine.State.RawCpi8.checkpoint_writes_shape8
#check @AspisRefine.State.RawCpi8.deposit_writes_shape8
#print axioms AspisRefine.State.RawCpi8.deposit_writes_shape8
#check @AspisRefine.State.RawCpi8.initialize_shape8
#print axioms AspisRefine.State.RawCpi8.initialize_shape8
#check @AspisRefine.State.RawCpi8.checkpoint_shape8
#print axioms AspisRefine.State.RawCpi8.checkpoint_shape8
#check @AspisRefine.State.RawCpi8.safe_pair_forest_settle_deposit_transfer_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_settle_deposit_transfer_v1
#check @AspisRefine.State.RawCpi8.deposit_shape8
#print axioms AspisRefine.State.RawCpi8.deposit_shape8
#check @AspisRefine.State.RawCpi8.append_good8
#print axioms AspisRefine.State.RawCpi8.append_good8
#check @AspisRefine.State.RawCpi8.invoke_good8
#print axioms AspisRefine.State.RawCpi8.invoke_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_good8
#check @AspisRefine.State.RawCpi8.invoke_copy_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_copy_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_copy_two_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_copy_two_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_copy_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_copy_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_copy_owner_and_account_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_copy_owner_and_account_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_copy_two_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_copy_two_v1_good8
#check @AspisRefine.State.RawCpi8.safe_create_pda8
#print axioms AspisRefine.State.RawCpi8.safe_create_pda8
#check @AspisRefine.State.RawCpi8.scope_of_good8
#print axioms AspisRefine.State.RawCpi8.scope_of_good8
#check @AspisRefine.State.RawCpi8.scope_append8
#print axioms AspisRefine.State.RawCpi8.scope_append8
#check @AspisRefine.State.RawCpi8.scope_pool8
#print axioms AspisRefine.State.RawCpi8.scope_pool8
#check @AspisRefine.State.RawCpi8.scope_root8
#print axioms AspisRefine.State.RawCpi8.scope_root8
#check @AspisRefine.State.RawCpi8.terminal_scope8
#print axioms AspisRefine.State.RawCpi8.terminal_scope8
#check @AspisRefine.State.RawPool8.terminal_dispatch8
#print axioms AspisRefine.State.RawPool8.terminal_dispatch8
#check @AspisRefine.State.RawMarker8.decode_wire8
#print axioms AspisRefine.State.RawMarker8.decode_wire8
#check @AspisRefine.State.RawMarker8.wire_nonzero8
#print axioms AspisRefine.State.RawMarker8.wire_nonzero8
#check @AspisRefine.State.RawMarker8.marker_codec8
#print axioms AspisRefine.State.RawMarker8.marker_codec8
#check @AspisRefine.State.RawMarker8.new_endpoint8
#print axioms AspisRefine.State.RawMarker8.new_endpoint8
#check @AspisRefine.State.RawMarker8.source_image8
#print axioms AspisRefine.State.RawMarker8.source_image8
#check @AspisRefine.State.RawMarker8.run_image8
#print axioms AspisRefine.State.RawMarker8.run_image8
#check @AspisRefine.State.RawMarker8.same_last8
#print axioms AspisRefine.State.RawMarker8.same_last8
#check @AspisRefine.State.RawMarker8.writes_last8
#print axioms AspisRefine.State.RawMarker8.writes_last8
#check @AspisRefine.State.RawMarker8.source_last8
#print axioms AspisRefine.State.RawMarker8.source_last8
#check @AspisRefine.State.RawMarker8.encode_validated8
#print axioms AspisRefine.State.RawMarker8.encode_validated8
#check @AspisRefine.State.RawMarker8.validated_digests8
#print axioms AspisRefine.State.RawMarker8.validated_digests8
#check @AspisRefine.State.RawMarker8.encode_wire8
#print axioms AspisRefine.State.RawMarker8.encode_wire8
#check @AspisRefine.State.RawPool8.all_source_scope8
#print axioms AspisRefine.State.RawPool8.all_source_scope8
#check @AspisRefine.State.RawPool8.system_program_ne_pool8
#print axioms AspisRefine.State.RawPool8.system_program_ne_pool8
#check @AspisRefine.State.RawPool8.cpi_fields8
#print axioms AspisRefine.State.RawPool8.cpi_fields8
#check @AspisRefine.State.RawPool8.fold_fields8
#print axioms AspisRefine.State.RawPool8.fold_fields8
#check @AspisRefine.State.RawPool8.recorded_of_fields8
#print axioms AspisRefine.State.RawPool8.recorded_of_fields8
#check @AspisRefine.State.RawPool8.old_same_frame8
#print axioms AspisRefine.State.RawPool8.old_same_frame8
#check @AspisRefine.State.RawPool8.f5_same_frame8
#print axioms AspisRefine.State.RawPool8.f5_same_frame8
#check @AspisX2.readonly8_of_existing16
#print axioms AspisX2.readonly8_of_existing16
#print AspisContracts.CoreArraySliceOps.poolSliceArrayEq
#print AspisContracts.RuntimeCpi.poolReadonly8
#print AspisRefine.State.RawDesign1.Recorded1
#print AspisRefine.State.Fold8.ExistingMarker8
#print AspisContracts.RuntimePoolOutcome3
#print AspisContracts.RuntimeFaithfulPool6
#print AspisContracts.RuntimeCpi.readonly16
#print AspisContracts.RUNTIME_CUSTODY21.poolForeign12
#print AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12
```

### AspisStateRawPoolFields8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawPoolFields8.lean`, SHA256 `b109cf7362a874d09dbbb01f7005e5009aec8f50525c829a39231f9f903ef8ed`, attempt `STATE-RAW-r8-AspisStateRawPoolFields8-1794998665528164000`.

Declarations: `all_source_scope8` :15, `system_program_ne_pool8` :51, `cpi_fields8` :70, `fold_fields8` :90, `recorded_of_fields8` :131.

Compiled output / axiom audit:

```text
AspisRefine.State.RawPool8.all_source_scope8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun k => (before k).copied_data.deref)
  (pool system : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (distinct : pool ≠ system)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (source : AspisRefine.Pool.VaultConfig.Write6.SourceLog solana pool accounts kind log) (key : solana_pubkey.Pubkey)
  (old : AspisRefine.State.Fold8.ExistingMarker8 pool before key), AspisRefine.State.RawCpi8.GoodScope8 key log
@AspisRefine.State.RawPool8.fold_fields8 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (readonly : AspisContracts.RuntimeCpi.poolReadonly8 u s) (verifier : AspisContracts.RuntimeCpi.readonly16 v)
  (write : AspisContracts.AccountWriteBoundary.poolWriteData w)
  (builders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12) (pool system : solana_pubkey.Pubkey)
  (id : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (distinct : pool ≠ system)
  (key : solana_pubkey.Pubkey) (log : List (AspisRefine.Pool.Combined30.Entry R))
  (shape : AspisRefine.State.RawCpi8.GoodScope8 key log)
  (excluded :
    ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
      (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
      (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
      AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key)
  (before : AspisX2.PhysicalAccountState) (bounds : AspisRefine.State.Fold9.AllWriteBounds9 u s v w before log)
  (owner : (before key).copied_owner = pool),
  AspisX2.systemConfig5 (AspisRefine.Pool.Faithful31.fold u s v w before log key) = AspisX2.systemConfig5 (before key)
'AspisRefine.State.RawPool8.all_source_scope8' depends on axioms: [propext,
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
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawPool8.system_program_ne_pool8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.State.RawPool8.cpi_fields8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.State.RawPool8.fold_fields8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.State.RawPool8.recorded_of_fields8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawCpiTerminal8
import RuntimeCpi_poolReadonly8
import AspisStateRawDesign1

/-! F5 scope fold: source-derived CPI/WRITE classification, then one endpoint.
No raw child of a Pool scope is traversed or counted separately. -/
noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.State.RawCpi8 AspisRefine.State.Fold9
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem all_source_scope8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun k => (before k).copied_data.deref))
    (pool system : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (distinct : pool ≠ system) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (kind : Write6.HandlerKind) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (source : Write6.SourceLog solana pool accounts kind log)
    (key : solana_pubkey.Pubkey) (old : Fold8.ExistingMarker8 pool before key) :
    GoodScope8 key log := by
  cases source with
  | «initialize» data rent r s log h =>
    apply scope_of_good8 key log
    apply initialize_shape8 key metas solana pool accounts data rent r s log h
    unfold initializeTrace at h
    repeat' (trace_steps h; casesm _ × _)
    all_goals
      obtain ⟨mint,va,hm,hva,planned⟩ := Initialize11.initialize_plan_vault11 pool accounts _ (by assumption)
      intro a input same
      have identical := Result.ok_injective (hva.symm.trans input)
      cases identical
      have forbidden := Initialize11.vault_plan_excludes_marker11 eqRow before borrow pool _ mint.key system
        systemId distinct va (owners _ _ hva) _ planned
      apply forbidden
      rwa [same]
  | checkpoint data rent r s log h =>
    exact scope_of_good8 key log (checkpoint_shape8 key solana pool accounts data rent r s log h)
  | deposit data rent r s log h =>
    exact scope_of_good8 key log (deposit_shape8 key metas before borrow solana pool accounts data rent r s log h old)
  | terminal data slot rent r s log h =>
    exact terminal_scope8 metas eqRow before borrow key pool accounts data slot rent r s log h old

/-- Builder identity only. The selected Pool/System distinction is the F2
precondition, not an inferred deployment observation. -/
theorem system_program_ne_pool8 (builders : SystemBuilders12)
    (pool system : solana_pubkey.Pubkey) (id : solana_sdk_ids.system_program.id = .ok system)
    (distinct : pool ≠ system) (ix : solana_instruction.Instruction) (built : SystemBuilt ix) :
    ix.program_id ≠ pool := by
  obtain ⟨create,transfer,allocate,assign,createSeed,allocateSeed,assignSeed,_⟩ := builders
  have identity : ∃ actual, solana_sdk_ids.system_program.id = .ok actual ∧ ix.program_id = actual := by
    cases built with
    | create p a n z o h => exact create p a n z o ix h
    | transfer p a n h => exact transfer p a n ix h
    | allocate a z h => exact allocate a z ix h
    | assign a o h => exact assign a o ix h
    | createSeed p a b seed n z o h => exact createSeed p a b seed n z o ix h
    | allocateSeed a b seed z o h => exact allocateSeed a b seed z o ix h
    | assignSeed a b seed o h => exact assignSeed a b seed o ix h
  obtain ⟨actual,ha,hi⟩ := identity
  have same : actual = system := Result.ok_injective (ha.symm.trans id)
  rw [hi,same]
  exact Ne.symm distinct

theorem cpi_fields8 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (readonly : AspisContracts.RuntimeCpi.poolReadonly8 u s)
    (builders : SystemBuilders12) (pool system : solana_pubkey.Pubkey)
    (id : solana_sdk_ids.system_program.id = .ok system) (distinct : pool ≠ system)
    (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (owner : (before key).copied_owner = pool) (c : CallRecord R)
    (shape : SafeIx8 key (instruction c)) :
    systemConfig5 (poolEffect u s before c key) = systemConfig5 (before key) := by
  rcases shape with built | absent
  · have ne := system_program_ne_pool8 builders pool system id distinct (instruction c) built
    have frame := foreign pool (instruction c) before key owner ne
    cases c <;> first | exact frame.1 _ | exact frame.2 _ _
  · have frame : poolEffect u s before c key = before key := by
      cases c <;> first | exact readonly.1 _ _ _ _ absent | exact readonly.2 _ _ _ _ _ absent
    rw [frame]

/-- Induction is on the source-computed primitive fold, not the raw children.
Only owner/data are preserved: fees and funding may affect marker lamports. -/
theorem fold_fields8 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (readonly : AspisContracts.RuntimeCpi.poolReadonly8 u s)
    (verifier : AspisContracts.RuntimeCpi.readonly16 v)
    (write : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (builders : SystemBuilders12) (pool system : solana_pubkey.Pubkey)
    (id : solana_sdk_ids.system_program.id = .ok system) (distinct : pool ≠ system)
    (key : solana_pubkey.Pubkey) (log : List (Entry R))
    (shape : GoodScope8 key log)
    (excluded : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log → a.key ≠ key)
    (before : PhysicalAccountState) (bounds : AllWriteBounds9 u s v w before log)
    (owner : (before key).copied_owner = pool) :
    systemConfig5 (fold u s v w before log key) = systemConfig5 (before key) := by
  induction log generalizing before with
  | nil => rfl
  | cons e rest ih =>
    have step : systemConfig5 (effect u s v w before e key) = systemConfig5 (before key) := by
      have one := shape e List.mem_cons_self
      cases e with
      | pool c => exact cpi_fields8 u s foreign readonly builders pool system id distinct before key owner c one
      | verifier c =>
        cases c with
        | invoke_for_return_data r a ix infos answer =>
          change systemConfig5 (v ix infos before key) = _
          rw [verifier ix infos before key (one key)]
      | WRITE a start stop bytes answer =>
        obtain ⟨_,hs,hz,he,ok⟩ := bounds [] rest a start stop bytes answer rfl
        have same := (write a start stop bytes before hs hz he ok).2.2.2 key
          (Ne.symm (excluded a start stop bytes answer List.mem_cons_self))
        change systemConfig5 (w a start stop bytes before key) = _
        rw [same]
    have tail : GoodScope8 key rest := fun x hx => shape x (List.mem_cons_of_mem _ hx)
    have ex : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ rest → a.key ≠ key :=
      fun a lo hi bytes ans mem => excluded a lo hi bytes ans (List.mem_cons_of_mem _ mem)
    have tb : AllWriteBounds9 u s v w (effect u s v w before e) rest := by
      intro prior tail a start stop bytes answer split
      have b := bounds (e :: prior) tail a start stop bytes answer (by rw [split]; rfl)
      exact b
    exact (ih tail ex (effect u s v w before e) tb ((congrArg Prod.fst step).trans owner)).trans step

theorem recorded_of_fields8 (pool : solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (same : systemConfig5 (after key) = systemConfig5 (before key))
    (old : RawDesign1.Recorded1 pool before key nf) : RawDesign1.Recorded1 pool after key nf := by
  have own := congrArg Prod.fst same
  have bytes : (after key).copied_data = (before key).copied_data := congrArg Prod.snd same
  rcases old with ⟨occupied,size,payload,decoded,nullifier⟩
  refine ⟨⟨own.trans occupied.1,?_⟩,?_,payload,?_,nullifier⟩
  · rw [bytes]; exact occupied.2
  · rw [bytes]; exact size
  · rw [bytes]; exact decoded

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @all_source_scope8
#check @fold_fields8
#print axioms all_source_scope8
#print axioms system_program_ne_pool8
#print axioms cpi_fields8
#print axioms fold_fields8
#print axioms recorded_of_fields8
end AspisRefine.State.RawPool8
end
```

### AspisStateRawPoolOld8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawPoolOld8.lean`, SHA256 `3cd6052c436ca539c40369c10a06c67558fcfb5a970161425b4c79c4729d6246`, attempt `STATE-RAW-r8-AspisStateRawPoolOld8-1794998828959624000`.

Declarations: `old_same_frame8` :9.

Compiled output / axiom audit:

```text
AspisRefine.State.RawPool8.old_same_frame8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
  (invoke : AspisX2.InvocationSemantics)
  (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v) (tokenExecute : AspisX2.SignedCopyTwoSemantics)
  (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
  (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (ix : AspisX2.solana_instruction.Instruction)
  (program : ix.program_id = pool) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (complete :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (faithful :
    AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
  (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
  (signedReadonly :
    ∀ (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
      AspisContracts.RuntimeCpi.readonly16 fun ix infos => s ix infos seeds)
  (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v) (system : solana_pubkey.Pubkey)
  (poolDistinct : pool ≠ system) (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)),
  ⋯
'AspisRefine.State.RawPool8.old_same_frame8' depends on axioms: [propext,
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
import AspisStateRawPoolFields8
noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem old_same_frame8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (tokenExecute : SignedCopyTwoSemantics)
    (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
    (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (writes : Writes6) (exec : Exec6)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body))
    (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
    (signedReadonly : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds))
    (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v)
    (system : solana_pubkey.Pubkey) (poolDistinct : pool ≠ system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    ∃ kind log, processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      SourceLog solana pool accounts kind log ∧ after = fold u s v w before log ∧
      (∀ key nf, RawDesign1.Recorded1 pool before key nf → RawDesign1.Recorded1 pool after key nf) := by
  obtain ⟨raw,kind,log,computed,source,endpoint,bounds,frames⟩ :=
    RawTargets7.f4_same_frame7 eqRow clone builders metas createMeta allocateMeta assignMeta transfer
      createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible
      invoke verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow
      pool writes exec ix program accounts signers after body complete outcome faithful system systemId entryOwner
  have owners := Initialize11.entry_owner_compat11 accounts
    (.call ix accounts signers before after true body) entryOwner
  have targets := RawTargets7.all_source_targets7 eqRow before borrow pool system accounts owners systemId
    solana kind log source
  refine ⟨raw,kind,log,computed,source,endpoint,?_⟩
  intro key nf old
  have marker := RawDesign1.recorded_existing1 pool before key nf old
  have shape := all_source_scope8 eqRow metas before borrow pool system systemId poolDistinct accounts owners
    kind log source key marker
  have excluded (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
      (answer : core.result.Result Unit solana_program_error.ProgramError) (member : .WRITE a start stop bytes answer ∈ log) : a.key ≠ key := by
    intro same
    apply targets a start stop bytes answer member
    rwa [same]
  have fields := fold_fields8 u s v w foreign (readonly8_of_existing16 u s unsignedReadonly signedReadonly)
    verifierReadonly writeBoundary systemBuilders pool system systemId poolDistinct key log shape excluded before bounds old.1.1
  apply recorded_of_fields8 pool before after key nf _ old
  rwa [endpoint]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @old_same_frame8
#print axioms old_same_frame8
end AspisRefine.State.RawPool8
end
```

### AspisStateRawPoolScope8.lean

Source `docs/research/future-version/lean/refine/AspisStateRawPoolScope8.lean`, SHA256 `5a085cdddaf40a032c1ecdf81f5a5b5c061451af3356bc9903ed7ccb0d88f550`, attempt `STATE-RAW-r8-AspisStateRawPoolScope8-1794999653038033000`.

Declarations: `f5_same_frame8` :16.

Compiled output / axiom audit:

```text
AspisRefine.State.RawPool8.f5_same_frame8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
  (VerifierAccepts : AspisRefine.Pool.VerifierAcceptance) (response : AspisX2.InvocationSemantics)
  (verifierBoundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation VerifierAccepts response))
  (verifierFrame :
    AspisContracts.RuntimeCpi.poolInvokeFrame (AspisRefine.Pool.verifierInvocation VerifierAccepts response) v)
  (tokenExecute : AspisX2.SignedCopyTwoSemantics)
  (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
  (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (ix : AspisX2.solana_instruction.Instruction)
  (program : ix.program_id = pool) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (complete :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (faithful :
    AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
  (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
  (signedReadonly :
    ∀ (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
      AspisContracts.RuntimeCpi.readonly16 fun ix infos => s ix infos seeds)
  (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v) (system : solana_pubkey.Pubkey), ⋯
'AspisRefine.State.RawPool8.f5_same_frame8' depends on axioms: [propext,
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
import AspisStateRawDispatch8
import AspisStateRawMarkerEndpoint8

/-! F5, ONE raw successful top-level Pool scope. The Pool scope is summarized
once by its adopted endpoint; none of its raw children is expanded. F3/F4 and
the source-computed primitive footprints prove preservation, while P1-ACC's
owner/208 conjunction, STATE's last-write provenance and the emitted codec
prove the new selected marker. RR, privacy and deployment are out of scope. -/
noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem f5_same_frame8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame (verifierInvocation VerifierAccepts response) v)
    (tokenExecute : SignedCopyTwoSemantics)
    (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
    (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (writes : Writes6) (exec : Exec6)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body))
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
    (signedReadonly : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds))
    (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v)
    (system : solana_pubkey.Pubkey) (poolDistinct : pool ≠ system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    (∀ key nf, RawDesign1.Recorded1 pool before key nf → RawDesign1.Recorded1 pool after key nf) ∧
    (ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8] →
      (∃ inputs layout account nf,
        pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
        pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
        Slice.index_usize accounts layout.marker_index = .ok account ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok nf ∧ RawDesign1.Recorded1 pool after account.key nf) ∧
      (∀ inputs layout account nf,
        pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) →
        pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) →
        Slice.index_usize accounts layout.marker_index = .ok account →
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok nf → RawDesign1.Recorded1 pool after account.key nf)) := by
  obtain ⟨raw,kind,log,computed,source,endpoint,old⟩ := old_same_frame8 eqRow clone builders metas
    createMeta allocateMeta assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible
    unsignedCopy createFrame createVisible (verifierInvocation VerifierAccepts response) verifierBoundary verifierFrame
    tokenExecute tokenBoundary tokenFrame writeBoundary before borrow pool writes exec ix program accounts signers
    after body complete outcome faithful systemBuilders foreign unsignedReadonly signedReadonly verifierReadonly
    system poolDistinct systemId entryOwner
  refine ⟨raw,old,?_⟩
  intro tag
  obtain ⟨slot,rent,runSource⟩ := terminal_dispatch8 sliceEq pool accounts ix.data.slice log computed tag
  obtain ⟨inputs,layout,account,nf,load,plan,index,nullifier,recorded⟩ := RawMarker8.new_endpoint8
    eqRow clone metas createExecute createBoundary u s createVisible createMeta allocateMeta assignMeta transfer
    ur sr createFrame VerifierAccepts response v verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame
    w writeBoundary (.call ix accounts signers before after true body) borrow sliceNe pool accounts ix.data.slice
    slot rent () () log runSource endpoint rfl entryOwner
  refine ⟨⟨inputs,layout,account,nf,load,plan,index,nullifier,recorded⟩,?_⟩
  intro inputs' layout' account' nf' load' plan' index' nullifier'
  have sameInputs := core.result.Result.Ok.inj (Result.ok_injective (load.symm.trans load'))
  subst inputs'
  have sameLayout := core.result.Result.Ok.inj (Result.ok_injective (plan.symm.trans plan'))
  subst layout'
  have sameAccount := Result.ok_injective (index.symm.trans index')
  subst account'
  have sameNullifier := Result.ok_injective (nullifier.symm.trans nullifier')
  subst nf'
  exact recorded

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @f5_same_frame8
#print axioms f5_same_frame8
end AspisRefine.State.RawPool8
end
```

### CoreArraySliceOps_poolSliceArrayEq.lean

Source `docs/research/future-version/lean/refine/contracts/CoreArraySliceOps_poolSliceArrayEq.lean`, SHA256 `b8667653e8f617111725e32e6815fb4d92091817fb5b5a03ceb6d4a3fbdec10f`, attempt `STATE-RAW-r8-CoreArraySliceOps_poolSliceArrayEq-1794999012561717000`.

Declarations: `AspisContracts.CoreArraySliceOps.poolSliceArrayEq` :12.

Compiled output / axiom audit:

```text
```

Exact source, including every hypothesis and proof:

```lean
import AspisX2.Funs

/-! Pool instance of the existing CoreArraySliceOps (HM-D) row, parallel to
CoreArraySliceOps_poolSliceArrayNe. Rust nightly-2026-09-17,
library/core/src/array/equality.rs:43-67: byte slice/array equality is
length-sensitive byte equality. This contract supplies no dispatch result.
https://github.com/rust-lang/rust/blob/923c95cdf/library/core/src/array/equality.rs
-/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.poolSliceArrayEq : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a =
      .ok (decide (s.val = a.val))
end AspisX2
```

### RuntimeCpi_poolReadonly8.lean

Source `docs/research/future-version/lean/refine/contracts/RuntimeCpi_poolReadonly8.lean`, SHA256 `68444a3bde5cf64db41163bddbcf90ce5f6c078caf22ca1bf279bffde109be52`, attempt `STATE-RAW-r8-RuntimeCpi_poolReadonly8-1794998585975715000`.

Declarations: `AspisContracts.RuntimeCpi.poolReadonly8` :14, `readonly8_of_existing16` :18.

Compiled output / axiom audit:

```text
'AspisX2.readonly8_of_existing16' depends on axioms: [propext, solana_pubkey.Pubkey, alloc.rc.Rc, core.cell.RefCell]
```

Exact source, including every hypothesis and proof:

```lean
import AspisVaultPoolArithmetic16

/-! Primitive writable-set projection of the ADOPTED RuntimeCpi row
(ASPIS-TRUST-ROWS-20261112:103,131-132): CPI changes no unpassed or read-only
account. This projection includes rejected invokes, whose effective changes
are rolled back, and all read-back wrappers. The same u/s interpretations
are used by RuntimeFaithfulPool6. No source classification, marker property,
whole-handler endpoint, raw-child correspondence or new trust kind occurs.
The per-success projections retained by STATE are special cases of this
unconditional writable footprint; success itself is never inferred here. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.Faithful31

def _root_.AspisContracts.RuntimeCpi.poolReadonly8
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  (∀ ix infos before key, ¬ instructionWritable ix key → u ix infos before key = before key) ∧
  (∀ ix infos seeds before key, ¬ instructionWritable ix key → s ix infos seeds before key = before key)
theorem readonly8_of_existing16 (u : InvocationPostState) (s : SignedInvocationPostState)
    (unsigned : AspisContracts.RuntimeCpi.readonly16 u)
    (signed : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds)) :
    AspisContracts.RuntimeCpi.poolReadonly8 u s :=
  ⟨unsigned, fun ix infos seeds before key h => signed seeds ix infos before key h⟩

#print axioms readonly8_of_existing16
end AspisX2
```
