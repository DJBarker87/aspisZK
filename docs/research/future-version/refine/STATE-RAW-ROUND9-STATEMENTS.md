# STATE-RAW round 9 — F6 full statements, contracts and proofs

All new elaborated theorem signatures, expanded target predicates, actual source selection and SDK bytes boundary:

```text
def AspisRefine.State.RawAdmission9.Address9 : (pool master : solana_pubkey.Pubkey) →
  (nf : AspisRefine.State.RawDesign1.Nullifier1) → (key : solana_pubkey.Pubkey) → Prop :=
fun pool master nf key =>
  ∃ encoding seed text,
    AspisX2.aspis_statement.atomic_statement.encode_digest_canonical nf = Aeneas.Std.Result.ok encoding ∧
      AspisX2.nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (key, seed)) ∧
        AspisX2.solana_pubkey.Pubkey.create_with_seed master text pool =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok key)
def AspisRefine.State.RawDesign1.Withdrawal1 : (pool : solana_pubkey.Pubkey) →
  (root : AspisRefine.Payment.Execution21) →
    (key : solana_pubkey.Pubkey) → (nf : AspisRefine.State.RawDesign1.Nullifier1) → Prop :=
fun pool root key nf =>
  match root with
  | AspisRefine.Payment.Execution21.call ix accounts signers before tentative Bool.true body =>
    ix.program_id = pool ∧
      List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8] ∧
        ∃ inputs pub layout a,
          AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
            inputs.request.public =
                AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub ∧
              pub.nullifier = nf ∧
                AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal
                      inputs.hints =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
                  accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok a ∧ a.key = key
  | x => False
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
def AspisContracts.SdkTypeModels.poolPubkeyBytes : Prop :=
(∀ (key : solana_pubkey.Pubkey) (bytes : Aeneas.Std.Array Aeneas.Std.U8 32#usize),
    AspisX2.solana_pubkey.Pubkey.to_bytes key = Aeneas.Std.Result.ok bytes →
      AspisX2.solana_pubkey.Pubkey.new_from_array bytes = Aeneas.Std.Result.ok key) ∧
  ∀ (bytes : Aeneas.Std.Array Aeneas.Std.U8 32#usize),
    ∃ key,
      AspisX2.solana_pubkey.Pubkey.new_from_array bytes = Aeneas.Std.Result.ok key ∧
        AspisX2.solana_pubkey.Pubkey.to_bytes key = Aeneas.Std.Result.ok bytes
AspisRefine.State.RawAdmission9.same_address9 : ∀ (pool master : solana_pubkey.Pubkey)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (first second : solana_pubkey.Pubkey)
  (a : AspisRefine.State.RawAdmission9.Address9 pool master nf first)
  (b : AspisRefine.State.RawAdmission9.Address9 pool master nf second), first = second
'AspisRefine.State.RawAdmission9.same_address9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]
AspisRefine.State.RawAdmission9.planned_address9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (pool : solana_pubkey.Pubkey) (account : AspisX2.solana_account_info.AccountInfo)
  (payload : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (h :
    AspisX2.nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool account payload =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok planned)),
  ∃ master,
    AspisX2.solana_pubkey.Pubkey.new_from_array payload.pool = Aeneas.Std.Result.ok master ∧
      AspisRefine.State.RawAdmission9.Address9 pool master payload.nullifier account.key
'AspisRefine.State.RawAdmission9.planned_address9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.State.RawAdmission9.prepare_address9 : ∀ {R : Type} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtimeOut)),
  ∃ master account nf,
    accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
      accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
        inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
          AspisRefine.State.RawAdmission9.Address9 pool master.key nf account.key
'AspisRefine.State.RawAdmission9.prepare_address9' depends on axioms: [propext,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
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
AspisRefine.State.RawAdmission9.terminal_selection9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool accounts data slot rent () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), ()), out)),
  ∃ inputs layout account nf master,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
            accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
              ¬AspisRefine.State.Occupied pool before account.key ∧
                AspisRefine.State.RawAdmission9.Address9 pool master.key nf account.key
'AspisRefine.State.RawAdmission9.terminal_selection9' depends on axioms: [propext,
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
AspisRefine.State.RawAdmission9.raw_selection9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (program : ix.program_id = pool)
  (tag : List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8])
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref),
  ∃ inputs layout account nf master,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
            accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
              ¬AspisRefine.State.Occupied pool before account.key ∧
                AspisRefine.State.RawAdmission9.Address9 pool master.key nf account.key
'AspisRefine.State.RawAdmission9.raw_selection9' depends on axioms: [propext,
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
AspisRefine.State.RawAdmission9.loaded_withdrawal9 : ∀ (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (program : ix.program_id = pool)
  (tag : List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8]) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (account : AspisX2.solana_account_info.AccountInfo)
  (load :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs))
  (plan :
    AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout))
  (index : accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account),
  (∃ pub,
      inputs.request.public =
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer pub) ∨
    ∃ pub,
      inputs.request.public =
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub ∧
        AspisRefine.State.RawDesign1.Withdrawal1 pool
          (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) account.key
          pub.nullifier
'AspisRefine.State.RawAdmission9.loaded_withdrawal9' depends on axioms: [propext,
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
AspisRefine.State.RawAdmission9.withdrawal_selection9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ¬AspisRefine.State.Occupied pool before key ∧
    ∃ master,
      accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
        AspisRefine.State.RawAdmission9.Address9 pool master.key nf key
'AspisRefine.State.RawAdmission9.withdrawal_selection9' depends on axioms: [propext,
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
AspisRefine.State.RawAdmission9.equal_withdrawals9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix₁ ix₂ : AspisX2.solana_instruction.Instruction)
  (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers₁ signers₂ : List solana_pubkey.Pubkey) (before₁ after₁ before₂ after₂ : AspisX2.PhysicalAccountState)
  (body₁ body₂ : AspisRefine.Payment.Execution21)
  (outcome₁ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (outcome₂ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (owners₁ :
    AspisContracts.EntryOwner accounts₁
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (owners₂ :
    AspisContracts.EntryOwner accounts₂
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (master₁ master₂ : AspisX2.solana_account_info.AccountInfo)
  (index₁ : accounts₁.index_usize 0#usize = Aeneas.Std.Result.ok master₁)
  (index₂ : accounts₂.index_usize 0#usize = Aeneas.Std.Result.ok master₂) (scope : master₁.key = master₂.key)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
  (withdrawal₁ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁) key₁ nf)
  (withdrawal₂ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂) key₂ nf),
  key₁ = key₂
'AspisRefine.State.RawAdmission9.equal_withdrawals9' depends on axioms: [propext,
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
AspisRefine.State.RawAdmission9.f6_same_frame9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (tag : List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8]),
  exec ix before = Option.some after ∧
    (∃ inputs layout account nf master,
        AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
          AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal
                inputs.hints =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
            accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
              inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
                accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
                  ¬AspisRefine.State.Occupied pool before account.key ∧
                    AspisRefine.State.RawAdmission9.Address9 pool master.key nf account.key ∧
                      AspisRefine.State.RawDesign1.Recorded1 pool after account.key nf ∧
                        ((∃ pub,
                            inputs.request.public =
                              AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer
                                pub) ∨
                          ∃ pub,
                            inputs.request.public =
                                AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal
                                  pub ∧
                              AspisRefine.State.RawDesign1.Withdrawal1 pool
                                (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
                                account.key pub.nullifier)) ∧
      ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
        AspisRefine.State.RawDesign1.Withdrawal1 pool
            (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf →
          ¬AspisRefine.State.Occupied pool before key ∧
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
              ∃ master,
                accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
                  AspisRefine.State.RawAdmission9.Address9 pool master.key nf key
'AspisRefine.State.RawAdmission9.f6_same_frame9' depends on axioms: [propext,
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
AspisRefine.State.RawAdmission9.authenticated_scope9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (load :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs))
  (request :
    inputs.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub),
  ∃ master,
    accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
      AspisX2.solana_pubkey.Pubkey.to_bytes master.key = Aeneas.Std.Result.ok pub.pool ∧
        inputs.master.identity.pool = pub.pool ∧
          pub.deployment_domain = inputs.master.identity.deployment_domain ∧
            AspisX2.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
                  (before master.key).copied_data.deref =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs.master) ∧
              master.owner = pool ∧
                AspisX2.pair_forest.master_address_matches pool inputs.master master.key =
                  Aeneas.Std.Result.ok Bool.true
'AspisRefine.State.RawAdmission9.authenticated_scope9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawAdmission9.public_scope_master9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (before₁ before₂ : AspisX2.PhysicalAccountState)
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data₁ data₂ : Aeneas.Std.Slice Aeneas.Std.U8) (inputs₁ inputs₂ : AspisX2.pair_forest.TerminalInputsV1)
  (pub₁ pub₂ : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (load₁ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₁ data₁ =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₁))
  (load₂ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₂ data₂ =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₂))
  (request₁ :
    inputs₁.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₁)
  (request₂ :
    inputs₂.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₂)
  (samePool : pub₁.pool = pub₂.pool) (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain),
  ∃ master₁ master₂,
    accounts₁.index_usize 0#usize = Aeneas.Std.Result.ok master₁ ∧
      accounts₂.index_usize 0#usize = Aeneas.Std.Result.ok master₂ ∧
        master₁.key = master₂.key ∧
          inputs₁.master.identity.deployment_domain = inputs₂.master.identity.deployment_domain
'AspisRefine.State.RawAdmission9.public_scope_master9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix₁ ix₂ : AspisX2.solana_instruction.Instruction)
  (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers₁ signers₂ : List solana_pubkey.Pubkey) (before₁ after₁ before₂ after₂ : AspisX2.PhysicalAccountState)
  (body₁ body₂ : AspisRefine.Payment.Execution21)
  (outcome₁ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (outcome₂ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (owners₁ :
    AspisContracts.EntryOwner accounts₁
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (owners₂ :
    AspisContracts.EntryOwner accounts₂
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (inputs₁ inputs₂ : AspisX2.pair_forest.TerminalInputsV1)
  (pub₁ pub₂ : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (load₁ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₁ ix₁.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₁))
  (load₂ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₂ ix₂.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₂))
  (request₁ :
    inputs₁.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₁)
  (request₂ :
    inputs₂.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₂)
  (samePool : pub₁.pool = pub₂.pool) (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
  (withdrawal₁ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁) key₁ nf)
  (withdrawal₂ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂) key₂ nf),
  key₁ = key₂
'AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9' depends on axioms: [propext,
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

## Source and axiom ledger

### AspisStateRawAddress9.lean

Source `docs/research/future-version/lean/refine/AspisStateRawAddress9.lean`, SHA256 `6970cd31412d86be98ac971ca277a983b1bb517f1cc6e88569caa9b3e9858bca`, attempt `STATE-RAW-r9-AspisStateRawAddress9-1795000399023826000`.

Declarations: `same_address9` :21, `planned_address9` :30, `prepare_address9` :52.

Compiled output / axiom audit:

```text
AspisRefine.State.RawAdmission9.same_address9 : ∀ (pool master : solana_pubkey.Pubkey)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (first second : solana_pubkey.Pubkey)
  (a : AspisRefine.State.RawAdmission9.Address9 pool master nf first)
  (b : AspisRefine.State.RawAdmission9.Address9 pool master nf second), first = second
AspisRefine.State.RawAdmission9.planned_address9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (pool : solana_pubkey.Pubkey) (account : AspisX2.solana_account_info.AccountInfo)
  (payload : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (h :
    AspisX2.nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool account payload =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok planned)),
  ∃ master,
    AspisX2.solana_pubkey.Pubkey.new_from_array payload.pool = Aeneas.Std.Result.ok master ∧
      AspisRefine.State.RawAdmission9.Address9 pool master payload.nullifier account.key
@AspisRefine.State.RawAdmission9.prepare_address9 : ∀ {R : Type} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtimeOut)),
  ∃ master account nf,
    accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
      accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
        inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
          AspisRefine.State.RawAdmission9.Address9 pool master.key nf account.key
'AspisRefine.State.RawAdmission9.same_address9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]
'AspisRefine.State.RawAdmission9.planned_address9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawAdmission9.prepare_address9' depends on axioms: [propext,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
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
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawTargetMarker7
import AspisStateRawDesign1
import contracts.SdkTypeModels_poolPubkeyBytes

/-! F6 source address identity. The authenticated master account is the
actual index-zero account; deployment bytes remain in the actual preparation.
Address determinism needs only program, master and request nullifier. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- Successful emitted address computation, canonical request encoding and
seeded provenance. This is an output of preparation, never a runtime row. -/
def Address9 (pool master : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (key : solana_pubkey.Pubkey) : Prop :=
  ∃ encoding seed text,
    aspis_statement.atomic_statement.encode_digest_canonical nf = .ok encoding ∧
    nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (key,seed)) ∧
    solana_pubkey.Pubkey.create_with_seed master text pool = .ok (.Ok key)

theorem same_address9 (pool master : solana_pubkey.Pubkey)
    (nf : RawDesign1.Nullifier1) (first second : solana_pubkey.Pubkey)
    (a : Address9 pool master nf first) (b : Address9 pool master nf second) : first = second := by
  obtain ⟨e,s,t,encoded,address,seeded⟩ := a
  obtain ⟨e',s',t',encoded',address',seeded'⟩ := b
  have same := Result.ok_injective (encoded.symm.trans encoded')
  subst e'
  exact congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (address.symm.trans address')))

theorem planned_address9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool account payload = .ok (.Ok planned)) :
    ∃ master, solana_pubkey.Pubkey.new_from_array payload.pool = .ok master ∧
      Address9 pool master payload.nullifier account.key := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  trace_steps h
  all_goals
    obtain ⟨master,encoding,address,seed,hm,he,ha,hn⟩ :
        ∃ master encoding address seed,
          solana_pubkey.Pubkey.new_from_array payload.pool = .ok master ∧
          aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1.canonical_nullifier_encoding payload = .ok encoding ∧
          nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (address,seed)) ∧
          core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey account.key address = .ok false := by
      exact ⟨_,_,_,_,by assumption,by assumption,by assumption,by assumption⟩
    have keyEq := key_eq_of_ne_false eqRow account.key address hn
    obtain ⟨text,seeded⟩ := Fold9.marker_address_is_seeded9 pool master encoding seed address ha
    exact ⟨master,hm,encoding,seed,text,he,keyEq ▸ ha,keyEq ▸ seeded⟩

theorem prepare_address9 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ master account nf,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Address9 pool master.key nf account.key := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  obtain ⟨master,hm,h⟩ := bind_ok_inv _ _ _ h
  pool_try
  pool_take
  pool_take
  pool_try
  pool_take
  pool_take
  pool_take
  pool_take
  pool_try
  obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok planned =>
    simp only [Aeneas.Std.lift,bind_ok] at h
    obtain ⟨⟨made,runtime1⟩,hmake,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok ready =>
      rcases ready with ⟨ready,createdLen⟩
      simp only [bind_ok] at h
      have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
      cases he
      obtain ⟨base,hbase,address⟩ := planned_address9 eqRow pool _ _ _ (by assumption)
      have roundtrip := bytesRow.1 master.key _ (by assumption)
      have same := Result.ok_injective (hbase.symm.trans roundtrip)
      subst base
      exact ⟨master,_,_,hm,by assumption,by assumption,address⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @same_address9
#check @planned_address9
#check @prepare_address9
#print axioms same_address9
#print axioms planned_address9
#print axioms prepare_address9
end AspisRefine.State.RawAdmission9
end
```

### AspisStateRawAdmission9.lean

Source `docs/research/future-version/lean/refine/AspisStateRawAdmission9.lean`, SHA256 `6b2d3f5096f5bcbc5ba559ed98c80a89495229c185dc10cfdaf0bf4b56b96bc1`, attempt `STATE-RAW-r9-AspisStateRawAdmission9-1795000420204700000`.

Declarations: `terminal_selection9` :14, `raw_selection9` :47.

Compiled output / axiom audit:

```text
AspisRefine.State.RawAdmission9.terminal_selection9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run solana pool accounts data slot rent () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), ()), out)),
  ∃ inputs layout account nf master,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
            accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
              ¬AspisRefine.State.Occupied pool before account.key ∧
                AspisRefine.State.RawAdmission9.Address9 pool master.key nf account.key
AspisRefine.State.RawAdmission9.raw_selection9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (program : ix.program_id = pool)
  (tag : List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8])
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref),
  ∃ inputs layout account nf master,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok nf ∧
            accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
              ¬AspisRefine.State.Occupied pool before account.key ∧
                AspisRefine.State.RawAdmission9.Address9 pool master.key nf account.key
'AspisRefine.State.RawAdmission9.terminal_selection9' depends on axioms: [propext,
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
'AspisRefine.State.RawAdmission9.raw_selection9' depends on axioms: [propext,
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
import AspisStateRawAddress9
import AspisStateRawPoolScope8

/-! F6 admission and authenticated address on the same successful ASQ8 call.
No endpoint or admission fact is assumed; source success comes from the adopted
same-frame compiler instance. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultCons.Trace6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem terminal_selection9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent () [] = .ok ((.Ok (),()),out)) :
    ∃ inputs layout account nf master,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ¬ Occupied pool before account.key ∧ Address9 pool master.key nf account.key := by
  have simulation := run_simulation solana pool accounts data slot rent () []
  unfold Projects at simulation
  rw [h] at simulation
  simp only [bind_ok] at simulation
  have plain : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent () = .ok (.Ok (),()) := simulation.symm
  obtain ⟨inputs,layout,marker,plan,created,rt1,account,load,prepare,index,admission⟩ :=
    terminal_admission eqRow before borrow pool accounts owners data slot rent () () plain
  have layoutSource := prepare_layout_call solana pool accounts inputs rent () rt1 layout marker plan created prepare
  obtain ⟨master,selected,nf,masterIndex,selectedIndex,nullifier,address⟩ :=
    prepare_address9 eqRow bytesRow solana pool accounts inputs rent () rt1 layout marker plan created prepare
  have same := Result.ok_injective (selectedIndex.symm.trans index)
  subst selected
  exact ⟨inputs,layout,account,nf,master,load,layoutSource,index,nullifier,masterIndex,admission,address⟩

/-- Source selection is derived at the actual raw successful ASQ8 root. It
covers both terminal variants; Withdrawal1 is obtained below by case analysis
of this actual loaded request. Raw children are not expanded. -/
theorem raw_selection9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8])
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref)) :
    ∃ inputs layout account nf master,
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ¬ Occupied pool before account.key ∧ Address9 pool master.key nf account.key := by
  obtain ⟨source,log,computed⟩ := outcome program rfl
  obtain ⟨slot,rent,runSource⟩ := RawPool8.terminal_dispatch8 sliceEq pool accounts ix.data.slice log computed tag
  exact terminal_selection9 eqRow bytesRow before borrow pool accounts
    (Initialize11.entry_owner_compat11 accounts _ entryOwner) ix.data.slice slot rent log runSource

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_selection9
#check @raw_selection9
#print axioms terminal_selection9
#print axioms raw_selection9
end AspisRefine.State.RawAdmission9
end
```

### AspisStateRawWithdrawal9.lean

Source `docs/research/future-version/lean/refine/AspisStateRawWithdrawal9.lean`, SHA256 `246bd25214a4d2a72b846c774f87ba94307c53f37d314f404c56206d91de6666`, attempt `STATE-RAW-r9-AspisStateRawWithdrawal9-1795000529909210000`.

Declarations: `loaded_withdrawal9` :10, `withdrawal_selection9` :30, `equal_withdrawals9` :65.

Compiled output / axiom audit:

```text
AspisRefine.State.RawAdmission9.loaded_withdrawal9 : ∀ (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (program : ix.program_id = pool)
  (tag : List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8]) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (account : AspisX2.solana_account_info.AccountInfo)
  (load :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs))
  (plan :
    AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout))
  (index : accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account),
  (∃ pub,
      inputs.request.public =
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer pub) ∨
    ∃ pub,
      inputs.request.public =
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub ∧
        AspisRefine.State.RawDesign1.Withdrawal1 pool
          (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) account.key
          pub.nullifier
AspisRefine.State.RawAdmission9.withdrawal_selection9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ¬AspisRefine.State.Occupied pool before key ∧
    ∃ master,
      accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
        AspisRefine.State.RawAdmission9.Address9 pool master.key nf key
AspisRefine.State.RawAdmission9.equal_withdrawals9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix₁ ix₂ : AspisX2.solana_instruction.Instruction)
  (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers₁ signers₂ : List solana_pubkey.Pubkey) (before₁ after₁ before₂ after₂ : AspisX2.PhysicalAccountState)
  (body₁ body₂ : AspisRefine.Payment.Execution21)
  (outcome₁ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (outcome₂ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (owners₁ :
    AspisContracts.EntryOwner accounts₁
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (owners₂ :
    AspisContracts.EntryOwner accounts₂
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (master₁ master₂ : AspisX2.solana_account_info.AccountInfo)
  (index₁ : accounts₁.index_usize 0#usize = Aeneas.Std.Result.ok master₁)
  (index₂ : accounts₂.index_usize 0#usize = Aeneas.Std.Result.ok master₂) (scope : master₁.key = master₂.key)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
  (withdrawal₁ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁) key₁ nf)
  (withdrawal₂ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂) key₂ nf),
  key₁ = key₂
'AspisRefine.State.RawAdmission9.loaded_withdrawal9' depends on axioms: [propext,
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
'AspisRefine.State.RawAdmission9.withdrawal_selection9' depends on axioms: [propext,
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
'AspisRefine.State.RawAdmission9.equal_withdrawals9' depends on axioms: [propext,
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
import AspisStateRawAdmission9

noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6

/-- Request case analysis makes the actual Withdrawal1 witnesses. The loader,
layout and selected account are outputs of successful source execution. -/
theorem loaded_withdrawal9
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8])
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (account : solana_account_info.AccountInfo)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs))
    (plan : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout))
    (index : Slice.index_usize accounts layout.marker_index = .ok account) :
    (∃ pub, inputs.request.public = .PrivateTransfer pub) ∨
    (∃ pub, inputs.request.public = .Withdrawal pub ∧
      RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) account.key pub.nullifier) := by
  cases h : inputs.request.public with
  | PrivateTransfer pub => exact Or.inl ⟨pub,rfl⟩
  | Withdrawal pub => exact Or.inr ⟨pub,rfl,program,tag,inputs,pub,layout,account,load,h,rfl,plan,index,rfl⟩

/-- Any Withdrawal1 tuple on this successful raw frame is the tuple selected
by the source, with admission and address provenance at its actual entry. -/
theorem withdrawal_selection9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (key : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (withdrawal : RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) key nf) :
    ¬ Occupied pool before key ∧ ∃ master,
      Slice.index_usize accounts 0#usize = .ok master ∧ Address9 pool master.key nf key := by
  obtain ⟨program,tag,inputs,pub,layout,account,load,pubEq,nullEq,plan,index,keyEq⟩ := withdrawal
  obtain ⟨i,l,a,n,m,load',plan',index',null',masterIndex,admission,address⟩ :=
    raw_selection9 eqRow bytesRow sliceEq pool ix accounts signers before after body program tag outcome entryOwner borrow
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans load))
  subst i
  have layoutEq := core.result.Result.Ok.inj (Result.ok_injective (plan'.symm.trans plan))
  subst l
  have accountEq := Result.ok_injective (index'.symm.trans index)
  subst a
  have nullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf := by
    rw [pubEq]
    simpa only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier] using congrArg Result.ok nullEq
  have nfEq := Result.ok_injective (null'.symm.trans nullifier)
  subst n
  subst key
  exact ⟨admission,m,masterIndex,address⟩

/-- Equal request nullifiers at two actual successful raw withdrawals with
the same authenticated index-zero master and program select the SAME key.
Address determinism is stronger than requiring deployment equality:
deployment is not an extra marker seed. -/
theorem equal_withdrawals9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey)
    (ix₁ ix₂ : solana_instruction.Instruction)
    (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (signers₁ signers₂ : List solana_pubkey.Pubkey)
    (before₁ after₁ before₂ after₂ : PhysicalAccountState) (body₁ body₂ : Execution21)
    (outcome₁ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (outcome₂ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (owners₁ : AspisContracts.EntryOwner accounts₁ (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (owners₂ : AspisContracts.EntryOwner accounts₂ (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₁ key).copied_data.deref))
    (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₂ key).copied_data.deref))
    (master₁ master₂ : solana_account_info.AccountInfo)
    (index₁ : Slice.index_usize accounts₁ 0#usize = .ok master₁)
    (index₂ : Slice.index_usize accounts₂ 0#usize = .ok master₂)
    (scope : master₁.key = master₂.key)
    (nf : RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
    (withdrawal₁ : RawDesign1.Withdrawal1 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁) key₁ nf)
    (withdrawal₂ : RawDesign1.Withdrawal1 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂) key₂ nf) :
    key₁ = key₂ := by
  obtain ⟨_,m₁,hm₁,a₁⟩ := withdrawal_selection9 eqRow bytesRow sliceEq pool ix₁ accounts₁ signers₁ before₁ after₁ body₁ outcome₁ owners₁ borrow₁ key₁ nf withdrawal₁
  obtain ⟨_,m₂,hm₂,a₂⟩ := withdrawal_selection9 eqRow bytesRow sliceEq pool ix₂ accounts₂ signers₂ before₂ after₂ body₂ outcome₂ owners₂ borrow₂ key₂ nf withdrawal₂
  have same₁ := Result.ok_injective (hm₁.symm.trans index₁)
  have same₂ := Result.ok_injective (hm₂.symm.trans index₂)
  subst m₁
  subst m₂
  rw [← scope] at a₂
  exact same_address9 pool master₁.key nf key₁ key₂ a₁ a₂

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @loaded_withdrawal9
#check @withdrawal_selection9
#check @equal_withdrawals9
#print axioms loaded_withdrawal9
#print axioms withdrawal_selection9
#print axioms equal_withdrawals9
end AspisRefine.State.RawAdmission9
end
```

### AspisStateRawScope9.lean

Source `docs/research/future-version/lean/refine/AspisStateRawScope9.lean`, SHA256 `3a373ad5bd10d449d07184e9268ba4e7cf2ebc588fbf999cb36635de6427641e`, attempt `STATE-RAW-r9-AspisStateRawScope9-1795000548679598000`.

Declarations: `f6_same_frame9` :13.

Compiled output / axiom audit:

```text
AspisRefine.State.RawAdmission9.f6_same_frame9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
  (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v), ⋯
'AspisRefine.State.RawAdmission9.f6_same_frame9' depends on axioms: [propext,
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
import AspisStateRawWithdrawal9

/-! F6: one complete raw successful ASQ8 scope. Admission/address witnesses
come from the pinned source; the endpoint record reuses F5, including the
P1-ACC owner/208 conjunction and emitted codec decode. F7 remains next. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem f6_same_frame9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8]) :
    exec ix before = some after ∧
    (∃ inputs layout account nf master,
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ¬ Occupied pool before account.key ∧ Address9 pool master.key nf account.key ∧
      RawDesign1.Recorded1 pool after account.key nf ∧
      ((∃ pub, inputs.request.public = .PrivateTransfer pub) ∨
       (∃ pub, inputs.request.public = .Withdrawal pub ∧
         RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) account.key pub.nullifier))) ∧
    (∀ key nf, RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) key nf →
      ¬ Occupied pool before key ∧ RawDesign1.Recorded1 pool after key nf ∧
        ∃ master, Slice.index_usize accounts 0#usize = .ok master ∧ Address9 pool master.key nf key) := by
  obtain ⟨raw,old,terminal⟩ := RawPool8.f5_same_frame8 eqRow clone builders metas createMeta allocateMeta
    assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy
    createFrame createVisible VerifierAccepts response verifierBoundary verifierFrame tokenExecute
    tokenBoundary tokenFrame writeBoundary before borrow pool writes exec ix program accounts signers
    after body complete outcome faithful sliceEq sliceNe systemBuilders foreign unsignedReadonly
    signedReadonly verifierReadonly system poolDistinct systemId entryOwner
  obtain ⟨selected,allSelected⟩ := terminal tag
  obtain ⟨inputs,layout,account,nf,master,load,plan,index,nullifier,masterIndex,admission,address⟩ :=
    raw_selection9 eqRow bytesRow sliceEq pool ix accounts signers before after body program tag outcome entryOwner borrow
  have recorded := allSelected inputs layout account nf load plan index nullifier
  refine ⟨raw,⟨inputs,layout,account,nf,master,load,plan,index,nullifier,masterIndex,admission,address,recorded,?_⟩,?_⟩
  · exact loaded_withdrawal9 pool ix accounts signers before after body program tag inputs layout account load plan index
  · intro key n withdrawal
    obtain ⟨admitted,master,mi,address⟩ := withdrawal_selection9 eqRow bytesRow sliceEq pool ix accounts signers
      before after body outcome entryOwner borrow key n withdrawal
    obtain ⟨_,_,i,p,l,a,hl,hp,hn,hplan,ha,hkey⟩ := withdrawal
    have requestNullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier i.request.public = .ok n := by
      rw [hp]
      simpa only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier] using congrArg Result.ok hn
    have record := allSelected i l a n hl hplan ha requestNullifier
    rw [hkey] at record
    exact ⟨admitted,record,master,mi,address⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @f6_same_frame9
#print axioms f6_same_frame9
end AspisRefine.State.RawAdmission9
end
```

### AspisStateRawAuthenticated9.lean

Source `docs/research/future-version/lean/refine/AspisStateRawAuthenticated9.lean`, SHA256 `3666807cc8ff64492c6a3cc7f7eacab5fecbd91c5d97f48e0d2ea0e78e0ebaf5`, attempt `STATE-RAW-r9-AspisStateRawAuthenticated9-1795000700434285000`.

Declarations: `authenticated_scope9` :12, `public_scope_master9` :39, `equal_authenticated_withdrawals9` :67.

Compiled output / axiom audit:

```text
AspisRefine.State.RawAdmission9.authenticated_scope9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (load :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs))
  (request :
    inputs.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub),
  ∃ master,
    accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
      AspisX2.solana_pubkey.Pubkey.to_bytes master.key = Aeneas.Std.Result.ok pub.pool ∧
        inputs.master.identity.pool = pub.pool ∧
          pub.deployment_domain = inputs.master.identity.deployment_domain ∧
            AspisX2.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
                  (before master.key).copied_data.deref =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs.master) ∧
              master.owner = pool ∧
                AspisX2.pair_forest.master_address_matches pool inputs.master master.key =
                  Aeneas.Std.Result.ok Bool.true
AspisRefine.State.RawAdmission9.public_scope_master9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (before₁ before₂ : AspisX2.PhysicalAccountState)
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data₁ data₂ : Aeneas.Std.Slice Aeneas.Std.U8) (inputs₁ inputs₂ : AspisX2.pair_forest.TerminalInputsV1)
  (pub₁ pub₂ : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (load₁ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₁ data₁ =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₁))
  (load₂ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₂ data₂ =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₂))
  (request₁ :
    inputs₁.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₁)
  (request₂ :
    inputs₂.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₂)
  (samePool : pub₁.pool = pub₂.pool) (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain),
  ∃ master₁ master₂,
    accounts₁.index_usize 0#usize = Aeneas.Std.Result.ok master₁ ∧
      accounts₂.index_usize 0#usize = Aeneas.Std.Result.ok master₂ ∧
        master₁.key = master₂.key ∧
          inputs₁.master.identity.deployment_domain = inputs₂.master.identity.deployment_domain
AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix₁ ix₂ : AspisX2.solana_instruction.Instruction)
  (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers₁ signers₂ : List solana_pubkey.Pubkey) (before₁ after₁ before₂ after₂ : AspisX2.PhysicalAccountState)
  (body₁ body₂ : AspisRefine.Payment.Execution21)
  (outcome₁ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (outcome₂ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (owners₁ :
    AspisContracts.EntryOwner accounts₁
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (owners₂ :
    AspisContracts.EntryOwner accounts₂
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (inputs₁ inputs₂ : AspisX2.pair_forest.TerminalInputsV1)
  (pub₁ pub₂ : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (load₁ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₁ ix₁.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₁))
  (load₂ :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts₂ ix₂.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs₂))
  (request₁ :
    inputs₁.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₁)
  (request₂ :
    inputs₂.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub₂)
  (samePool : pub₁.pool = pub₂.pool) (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
  (withdrawal₁ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁) key₁ nf)
  (withdrawal₂ :
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂) key₂ nf),
  key₁ = key₂
'AspisRefine.State.RawAdmission9.authenticated_scope9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawAdmission9.public_scope_master9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9' depends on axioms: [propext,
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
import AspisStateRawScope9
import AspisPoolTerminalRequestTransport

/-! Explicit authentication of the source scope used in F6's address join.
These reuse the accepted loader/validator refinements. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment

/-- The actual loaded withdrawal binds Pool/deployment bytes to the parsed
master and its emitted PDA check, and decodes that master from entry bytes. -/
theorem authenticated_scope9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (request : inputs.request.public = .Withdrawal pub) :
    ∃ master, Slice.index_usize accounts 0#usize = .ok master ∧
      solana_pubkey.Pubkey.to_bytes master.key = .ok pub.pool ∧
      inputs.master.identity.pool = pub.pool ∧
      pub.deployment_domain = inputs.master.identity.deployment_domain ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
        (before master.key).copied_data.deref = .ok (.Ok inputs.master) ∧
      master.owner = pool ∧ pair_forest.master_address_matches pool inputs.master master.key = .ok true := by
  obtain ⟨master,checkpoint,lane,requestBytes,mi,ci,li,decoded,requestDecode,validated⟩ :=
    terminal_load_calls pool accounts data inputs load
  obtain ⟨bytes,identity,deployment⟩ := withdrawal_request_master pool master checkpoint lane
    inputs.master inputs.checkpoint inputs.lane inputs.request pub request validated
  obtain ⟨physical,owner,pda⟩ := terminal_master_data eqRow
    (fun key => (before key).copied_data.deref) borrow pool master inputs.master decoded
  exact ⟨master,mi,bytes,identity,deployment,physical,owner,pda⟩

/-- Equal authenticated public Pool bytes recover the SAME actual master key
through the SDK bytes inverse. Deployment equality remains explicit as the
scope being compared; the stronger address law does not use it as a seed. -/
theorem public_scope_master9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (before₁ before₂ : PhysicalAccountState)
    (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₁ key).copied_data.deref))
    (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₂ key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (data₁ data₂ : Slice U8) (inputs₁ inputs₂ : pair_forest.TerminalInputsV1)
    (pub₁ pub₂ : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (load₁ : pair_forest.load_terminal_inputs_v1 pool accounts₁ data₁ = .ok (.Ok inputs₁))
    (load₂ : pair_forest.load_terminal_inputs_v1 pool accounts₂ data₂ = .ok (.Ok inputs₂))
    (request₁ : inputs₁.request.public = .Withdrawal pub₁)
    (request₂ : inputs₂.request.public = .Withdrawal pub₂)
    (samePool : pub₁.pool = pub₂.pool)
    (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain) :
    ∃ master₁ master₂, Slice.index_usize accounts₁ 0#usize = .ok master₁ ∧
      Slice.index_usize accounts₂ 0#usize = .ok master₂ ∧ master₁.key = master₂.key ∧
      inputs₁.master.identity.deployment_domain = inputs₂.master.identity.deployment_domain := by
  obtain ⟨m₁,i₁,b₁,_,d₁,_⟩ := authenticated_scope9 eqRow before₁ borrow₁ pool accounts₁ data₁ inputs₁ pub₁ load₁ request₁
  obtain ⟨m₂,i₂,b₂,_,d₂,_⟩ := authenticated_scope9 eqRow before₂ borrow₂ pool accounts₂ data₂ inputs₂ pub₂ load₂ request₂
  have k₁ := bytesRow.1 m₁.key pub₁.pool b₁
  have k₂ := bytesRow.1 m₂.key pub₂.pool b₂
  rw [← samePool] at k₂
  exact ⟨m₁,m₂,i₁,i₂,Result.ok_injective (k₁.symm.trans k₂),d₁.symm.trans (sameDeployment.trans d₂)⟩

/-- The public-field version of the raw address join. Loaded request equations
are observations on THESE raw inputs; authentication and master equality are
derived, not supplied. The endpoint/admission conjunction is f6_same_frame9. -/
theorem equal_authenticated_withdrawals9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey)
    (ix₁ ix₂ : solana_instruction.Instruction)
    (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (signers₁ signers₂ : List solana_pubkey.Pubkey)
    (before₁ after₁ before₂ after₂ : PhysicalAccountState) (body₁ body₂ : Execution21)
    (outcome₁ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (outcome₂ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (owners₁ : AspisContracts.EntryOwner accounts₁ (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (owners₂ : AspisContracts.EntryOwner accounts₂ (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₁ key).copied_data.deref))
    (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₂ key).copied_data.deref))
    (inputs₁ inputs₂ : pair_forest.TerminalInputsV1)
    (pub₁ pub₂ : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (load₁ : pair_forest.load_terminal_inputs_v1 pool accounts₁ ix₁.data.slice = .ok (.Ok inputs₁))
    (load₂ : pair_forest.load_terminal_inputs_v1 pool accounts₂ ix₂.data.slice = .ok (.Ok inputs₂))
    (request₁ : inputs₁.request.public = .Withdrawal pub₁)
    (request₂ : inputs₂.request.public = .Withdrawal pub₂)
    (samePool : pub₁.pool = pub₂.pool)
    (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain)
    (nf : RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
    (withdrawal₁ : RawDesign1.Withdrawal1 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁) key₁ nf)
    (withdrawal₂ : RawDesign1.Withdrawal1 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂) key₂ nf) :
    key₁ = key₂ := by
  obtain ⟨m₁,m₂,i₁,i₂,scope,_⟩ := public_scope_master9 eqRow bytesRow before₁ before₂ borrow₁ borrow₂
    pool accounts₁ accounts₂ ix₁.data.slice ix₂.data.slice inputs₁ inputs₂ pub₁ pub₂ load₁ load₂
    request₁ request₂ samePool sameDeployment
  exact equal_withdrawals9 eqRow bytesRow sliceEq pool ix₁ ix₂ accounts₁ accounts₂ signers₁ signers₂
    before₁ after₁ before₂ after₂ body₁ body₂ outcome₁ outcome₂ owners₁ owners₂ borrow₁ borrow₂
    m₁ m₂ i₁ i₂ scope nf key₁ key₂ withdrawal₁ withdrawal₂

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @authenticated_scope9
#check @public_scope_master9
#check @equal_authenticated_withdrawals9
#print axioms authenticated_scope9
#print axioms public_scope_master9
#print axioms equal_authenticated_withdrawals9
end AspisRefine.State.RawAdmission9
end
```

### AspisStateRawAudit9.lean

Source `docs/research/future-version/lean/refine/AspisStateRawAudit9.lean`, SHA256 `b6b7f6f80c1af8eefd77eb310f3b0bab7455256eaf3fe1300d1b6600699c8c09`, attempt `STATE-RAW-r9-AspisStateRawAudit9-1795000721378475000`.

Declarations: .

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawAuthenticated9

/-! Final integration audit for the new F6 declarations only. Accepted imported
gates are reused by reference and are not replayed. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print AspisRefine.State.RawAdmission9.Address9
#print AspisRefine.State.RawDesign1.Withdrawal1
#print AspisRefine.State.RawDesign1.Recorded1
#print AspisContracts.SdkTypeModels.poolPubkeyBytes
#check @AspisRefine.State.RawAdmission9.same_address9
#print axioms AspisRefine.State.RawAdmission9.same_address9
#check @AspisRefine.State.RawAdmission9.planned_address9
#print axioms AspisRefine.State.RawAdmission9.planned_address9
#check @AspisRefine.State.RawAdmission9.prepare_address9
#print axioms AspisRefine.State.RawAdmission9.prepare_address9
#check @AspisRefine.State.RawAdmission9.terminal_selection9
#print axioms AspisRefine.State.RawAdmission9.terminal_selection9
#check @AspisRefine.State.RawAdmission9.raw_selection9
#print axioms AspisRefine.State.RawAdmission9.raw_selection9
#check @AspisRefine.State.RawAdmission9.loaded_withdrawal9
#print axioms AspisRefine.State.RawAdmission9.loaded_withdrawal9
#check @AspisRefine.State.RawAdmission9.withdrawal_selection9
#print axioms AspisRefine.State.RawAdmission9.withdrawal_selection9
#check @AspisRefine.State.RawAdmission9.equal_withdrawals9
#print axioms AspisRefine.State.RawAdmission9.equal_withdrawals9
#check @AspisRefine.State.RawAdmission9.f6_same_frame9
#print axioms AspisRefine.State.RawAdmission9.f6_same_frame9

#check @AspisRefine.State.RawAdmission9.authenticated_scope9
#print axioms AspisRefine.State.RawAdmission9.authenticated_scope9
#check @AspisRefine.State.RawAdmission9.public_scope_master9
#print axioms AspisRefine.State.RawAdmission9.public_scope_master9
#check @AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9
#print axioms AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9
```
