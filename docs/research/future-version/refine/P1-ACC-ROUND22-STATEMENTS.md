# Round 22 full statements and axiom audits

## AspisSettlementPayout22

```lean
AspisRefine.Payment.settlement_payout_fields22 : ∀ (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes) (r : AspisRefine.Payment.PaymentRun19)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (infos : Aeneas.Std.Array AspisX2.solana_account_info.AccountInfo 5#usize)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)))
  (attributed : AspisRefine.Payment.SourceSettlement22 r p infos seeds) (amount : ℕ)
  (destination : AspisRefine.Adapter.Address) (ha : ↑p.amount = amount)
  (hd : AspisX2.solana_pubkey.Pubkey.to_bytes p.destination = Aeneas.Std.Result.ok destination),
  ∃ inputs pub vs ds,
    AspisX2.pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      inputs.request.public =
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub ∧
        ↑pub.amount = amount ∧
          pub.destination_token_account = destination ∧
            ↑vs.amount + amount = ↑p.vault_before ∧
              ↑ds.amount = ↑p.destination_before + amount ∧ vs.mint = p.mint ∧ ds.mint = p.mint
'AspisRefine.Payment.settlement_payout_fields22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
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
 AspisX2.core.option.Option.unwrap_or_default,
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
AspisRefine.Payment.settlement_event_payout_fields22 : ∀ (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (atom : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (invoke :
    AspisX2.solana_instruction.Instruction →
      Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
        List solana_pubkey.Pubkey →
          AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Bool → AspisRefine.Payment.Execution21 → Prop)
  (rollback :
    AspisX2.PhysicalAccountState →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (run : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisRefine.Payment.PaymentRun19)
  (tx : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisRefine.Payment.Transaction21)
  (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
  (vaultAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (rootIndex cpiIndex : ℕ) (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (x : AspisR1.LiteralTranscript.Public) (amount : ℕ) (destination : AspisRefine.Adapter.Address)
  (hp :
    AspisRefine.Payment.settlementPayout22 atom invoke rollback run tx statementAt vaultAt rootIndex cpiIndex H x amount
      destination),
  ∃ inputs pub,
    AspisX2.pair_forest.load_terminal_inputs_v1 (run H).program (run H).accounts (run H).data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      inputs.request.public =
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub ∧
        ↑pub.amount = amount ∧ pub.destination_token_account = destination
'AspisRefine.Payment.settlement_event_payout_fields22' depends on axioms: [propext,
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

## AspisSettlementPaymentBound22

```lean
AspisRefine.Payment.settlement_payout_without_extraction_bound22 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
  (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap) (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
  (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
  (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
  (ContractClone : AspisContracts.TrustedStd.rangeClone) (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ)
  (hq :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q)
  (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x : AspisR1.LiteralTranscript.Public)
  (amount : ℕ) (destination : AspisRefine.Adapter.Address)
  (run : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisRefine.Payment.PaymentRun19)
  (fallback : AspisRefine.Stage2.EntryContext)
  (tx : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisRefine.Payment.Transaction21)
  (atom : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (invoke :
    AspisX2.solana_instruction.Instruction →
      Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
        List solana_pubkey.Pubkey →
          AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Bool → AspisRefine.Payment.Execution21 → Prop)
  (rollback :
    AspisX2.PhysicalAccountState →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (rootIndex cpiIndex : ℕ) (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (enter : AspisRefine.Payment.Targets.ValidatorEntry)
  (entryReconstruction : AspisRefine.Payment.Targets.EntryReconstruction dc lc enter)
  (entryBorrowDomain : AspisRefine.Payment.Targets.EntryBorrowDomain dc lc)
  (execute : AspisRefine.Payment.Targets.ValidatorExecution)
  (pinnedExecution :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.PinnedExecution (AspisRefine.Payment.runContext19 dc lc (run H) fallback).program_id
        execute)
  (writes : AspisRefine.Payment.InvocationWrites)
  (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
  (setWrites :
    solana_pubkey.Pubkey → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result AspisRefine.Payment.ReturnWrites)
  (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
  (setterSuffix :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.SetterSuffix dc lc
        (AspisRefine.Payment.runContext19 dc lc (run H) fallback).program_id writes setWrites)
  (imageHash : solana_pubkey.Pubkey → Aeneas.Std.U64 → String)
  (idImage :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex H x amount
          destination →
        AspisRefine.Payment.Targets.VerifierImageAt imageHash
          (AspisRefine.Payment.runContext19 dc lc (run H) fallback).program_id (run H).slot)
  (computeUnits : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → ℕ) (computeBudget : ℕ)
  (cu :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex H x amount
          destination →
        computeUnits H ≤ computeBudget)
  (statementImage :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex H x amount
          destination →
        (AspisV8R19.MemoizedProgramLaw.eval H P).2.statement = x)
  (runtimeDigest :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex H x amount
          destination →
        AspisContracts.RuntimeSha256Value.digest H)
  (inputImage :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (o : AspisRefine.Stage2.Observation),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex H x amount
          destination →
        AspisRefine.Stage2.observed (AspisRefine.dig H) (AspisRefine.Payment.runContext19 dc lc (run H) fallback) =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok o) →
          AspisRefine.Stage2.InputImage o.2.1 o.2.2.1 (AspisV8R19.MemoizedProgramLaw.eval H P).2),
  (AspisV8R19.OracleResampling.mean fun H =>
      AspisV8R19.OracleResampling.mean fun coins =>
        AspisV8R19.CausalFirstHitUnionBound.indicator
          (AspisRefine.Payment.payWithoutExtraction19
            (AspisRefine.Payment.settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) D
            P
            (AspisRefine.Extension.extendWith (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P))
              H g)
            x amount destination coins)) ≤
    AspisR1.BinCombinedMerkleCollision.kappa (Q + 1111) +
            (↑Q * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1 / 2 ^ 126 +
        1 / 2 ^ 454 +
      AspisRefine.Payment.poolJoinLoss19
'AspisRefine.Payment.settlement_payout_without_extraction_bound22' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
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
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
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
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]

```

