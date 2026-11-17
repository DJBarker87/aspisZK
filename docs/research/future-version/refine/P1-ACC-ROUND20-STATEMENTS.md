# Round 20 full statements and axioms

Local source/helper and model-interface results; no new payment security inequality or discharged row. The existing inequality is printed unchanged.

## AspisPaymentRound20Audit

Source: `docs/research/future-version/lean/refine/AspisPaymentRound20Audit.lean`, sha256 `c56b6a7a4c3e388dc10bb4710cc363c4f5e3b8171947747f311e3f4575587b31`.


```text
AspisRefine.Payment.physical_payout_without_extraction_bound19 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
  (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap) (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
  (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
  (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
  (ContractClone : AspisContracts.TrustedStd.rangeClone) (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ)
  (hq :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q)
  (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (committed : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Bool)
  (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (before after : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisX2.PhysicalAccountState)
  (x : AspisR1.LiteralTranscript.Public) (amount : ℕ) (destination : AspisRefine.Adapter.Address)
  (run : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisRefine.Payment.PaymentRun19)
  (fallback : AspisRefine.Stage2.EntryContext) (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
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
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        AspisRefine.Payment.Targets.VerifierImageAt imageHash
          (AspisRefine.Payment.runContext19 dc lc (run H) fallback).program_id (run H).slot)
  (computeUnits : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → ℕ) (computeBudget : ℕ)
  (cu :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        computeUnits H ≤ computeBudget)
  (cellBytes :
    AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Aeneas.Std.Slice Aeneas.Std.U8)) → Aeneas.Std.Slice Aeneas.Std.U8)
  (refBytes : AspisX1.core.cell.Ref (Aeneas.Std.Slice Aeneas.Std.U8) → Aeneas.Std.Slice Aeneas.Std.U8)
  (s2Borrow :
    AspisContracts.S2TrustedSdkBorrow.tryBorrowData AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
  (s2Deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
  (poolBorrow :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before H key).copied_data.deref)
  (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  (createExecute : AspisX2.SignedCopyOneSemantics) (createPost : AspisX2.SignedInvocationPostState)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
  (unsignedPost :
    AspisX2.solana_instruction.Instruction →
      Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
        AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState)
  (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
  (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
  (verifierPost : AspisX2.InvocationPostState)
  (verifierFrame :
    AspisContracts.RuntimeCpi.poolInvokeFrame
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response) verifierPost)
  (settleExecute : AspisX2.SignedCopyTwoSemantics) (settlementPost : AspisX2.SignedInvocationPostState)
  (settleBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo settleExecute)
  (settleVisible :
    ∀ (state : AspisX2.PhysicalAccountState),
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData settleExecute
        (AspisRefine.Pool.physicalPostData settlementPost state))
  (settleFrame : AspisContracts.RuntimeCpi.poolFrame settleExecute settlementPost)
  (writePost : AspisX2.WriteDataPostState) (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
  (poolExecute :
    (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
      Aeneas.Std.Result
        (Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError ×
          AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (poolPinnedExecution :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        poolExecute H =
          AspisX2.pair_forest.process_pair_forest_terminal_v1
            AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 (run H).program
            (run H).accounts (run H).data (run H).slot (run H).rent (run H).before)
  (filteredBoundaryAt :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.FilteredBoundaryAt dc lc
        (AspisRefine.Payment.runContext19 dc lc (run H) fallback).program_id response)
  (sharedIdentity : solana_pubkey.Pubkey → AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
  (sharedHints : solana_pubkey.Pubkey → AspisX2.vault.VaultBumpHintsV1)
  (masterFallback : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
  (directoryPolicy :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
      (inputs : AspisX2.pair_forest.TerminalInputsV1) (master : AspisX2.solana_account_info.AccountInfo)
      (vh : AspisX2.vault.VaultBumpHintsV1),
      AspisX2.pair_forest.load_terminal_inputs_v1 (run H).program (run H).accounts (run H).data =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) →
        (run H).accounts.index_usize 0#usize = Aeneas.Std.Result.ok master →
          inputs.hints.vault = Aeneas.Std.Result.ok vh →
            AspisRefine.Pool.DirectoryPolicyAt sharedIdentity
              (fun key =>
                (AspisRefine.Pool.masterDirectory (fun key => (before H key).copied_data.deref) masterFallback
                    key).identity)
              sharedHints (fun x => vh) master.key)
  (deployed : String → Prop)
  (creates changes : String → solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop)
  (preexists : solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop)
  (poolHistoryCreation :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.PoolHistoryCreation19 (run H).program deployed creates)
  (poolHistoryAuthority : AspisRefine.Payment.Targets.PoolHistoryAuthority19 deployed changes)
  (poolHistoryPrestate :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.PoolHistoryPrestate19 (run H).program preexists)
  (authorityAt : solana_pubkey.Pubkey → Aeneas.Std.U64 → Option solana_pubkey.Pubkey)
  (trustedPoolAuthority : solana_pubkey.Pubkey → Bool)
  (poolUpgradeAuthority :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.PoolUpgradeAuthority19 authorityAt trustedPoolAuthority (run H).program)
  (poolImageAt :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        AspisRefine.Payment.Targets.PoolImageAt19 imageHash (run H).program (run H).slot)
  (payoutEntry :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        AspisRefine.Payment.HandlerSuccess19 (run H))
  (payoutFields :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        ∃ inputs pub,
          AspisX2.pair_forest.load_terminal_inputs_v1 (run H).program (run H).accounts (run H).data =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
            inputs.request.public =
                AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub ∧
              ↑pub.amount = amount ∧ pub.destination_token_account = destination)
  (statementImage :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        (AspisV8R19.MemoizedProgramLaw.eval H P).2.statement = x)
  (runtimeDigest :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        AspisContracts.RuntimeSha256Value.digest H)
  (inputImage :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (o : AspisRefine.Stage2.Observation),
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
        AspisRefine.Stage2.observed (AspisRefine.dig H) (AspisRefine.Payment.runContext19 dc lc (run H) fallback) =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok o) →
          AspisRefine.Stage2.InputImage o.2.1 o.2.2.1 (AspisV8R19.MemoizedProgramLaw.eval H P).2),
  (AspisV8R19.OracleResampling.mean fun H =>
      AspisV8R19.OracleResampling.mean fun coins =>
        AspisV8R19.CausalFirstHitUnionBound.indicator
          (AspisRefine.Payment.payWithoutExtraction19
            (AspisRefine.Payment.physicalPayout19 committed statementAt vault before after) D P
            (AspisRefine.Extension.extendWith (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P))
              H g)
            x amount destination coins)) ≤
    AspisR1.BinCombinedMerkleCollision.kappa (Q + 1111) +
            (↑Q * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1 / 2 ^ 126 +
        1 / 2 ^ 454 +
      AspisRefine.Payment.poolJoinLoss19
'AspisRefine.Payment.physical_payout_without_extraction_bound19' depends on axioms: [propext,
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
AspisRefine.Payment.physical_observation_failed_call20 : ∀
  (committed : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Bool)
  (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (before after : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisX2.PhysicalAccountState)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x : AspisR1.LiteralTranscript.Public)
  (amount : ℕ) (destination : AspisRefine.Adapter.Address) (r : AspisRefine.Payment.PaymentRun19),
  AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
    ∃ bad,
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination ∧
        ¬AspisRefine.Payment.HandlerSuccess19 bad ∧
          ¬∃ inputs,
              AspisX2.pair_forest.load_terminal_inputs_v1 bad.program bad.accounts bad.data =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs)
'AspisRefine.Payment.physical_observation_failed_call20' depends on axioms: [propext,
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
AspisRefine.Payment.physical_observation_relabel20 : ∀
  (committed : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Bool)
  (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (before after : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisX2.PhysicalAccountState)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x y : AspisR1.LiteralTranscript.Public)
  (amount : ℕ) (destination : AspisRefine.Adapter.Address),
  AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
    AspisRefine.Payment.physicalPayout19 committed (fun x => y) vault before after H y amount destination
'AspisRefine.Payment.physical_observation_relabel20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
```

## AspisPaymentObservationGap20

Source: `docs/research/future-version/lean/refine/AspisPaymentObservationGap20.lean`, sha256 `be90fb6eb9f9025ac6d793ac1eb9aea4fbfbb689066e0d2b510794d709978b18`.

- `AspisPaymentObservationGap20.lean:13`: `def emptyInstruction20 (r : PaymentRun19) : PaymentRun19 :=`
- `AspisPaymentObservationGap20.lean:16`: `theorem empty_instruction_load20 (r : PaymentRun19) :`
- `AspisPaymentObservationGap20.lean:38`: `theorem empty_instruction_execution20 (r : PaymentRun19) :`
- `AspisPaymentObservationGap20.lean:47`: `theorem empty_instruction_not_success20 (r : PaymentRun19) :`
- `AspisPaymentObservationGap20.lean:59`: `theorem physical_observation_failed_call20`
- `AspisPaymentObservationGap20.lean:82`: `theorem physical_observation_relabel20`

```text
/home/dombarker/project-offloads/future-version-20261111/p0/acc/src-r20/AspisPaymentObservationGap20.lean:36:8: warning: This simp argument is unused:
  core.convert.FromSame

Hint: Omit it from the simp argument list.
  [apply] simp [core.convert.FromSame.from, Aeneas.Std.bind]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/acc/src-r20/AspisPaymentObservationGap20.lean:36:31: warning: This simp argument is unused:
  core.convert.FromSame.from

Hint: Omit it from the simp argument list.
  [apply] simp [core.convert.FromSame, Aeneas.Std.bind]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/acc/src-r20/AspisPaymentObservationGap20.lean:36:59: warning: This simp argument is unused:
  Aeneas.Std.bind

Hint: Omit it from the simp argument list.
  [apply] simp [core.convert.FromSame, core.convert.FromSame.from]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.Payment.empty_instruction_load20 : ∀ (r : AspisRefine.Payment.PaymentRun19),
  AspisX2.pair_forest.load_terminal_inputs_v1 r.program r.accounts (AspisRefine.Payment.emptyInstruction20 r).data =
    Aeneas.Std.Result.ok
      (Aeneas.Std.core.result.Result.Err AspisX2.solana_program_error.ProgramError.InvalidInstructionData)
AspisRefine.Payment.empty_instruction_execution20 : ∀ (r : AspisRefine.Payment.PaymentRun19),
  AspisX2.pair_forest.process_pair_forest_terminal_v1
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 r.program r.accounts
      (AspisRefine.Payment.emptyInstruction20 r).data r.slot r.rent r.before =
    Aeneas.Std.Result.ok
      (Aeneas.Std.core.result.Result.Err AspisX2.solana_program_error.ProgramError.InvalidInstructionData, r.before)
AspisRefine.Payment.empty_instruction_not_success20 : ∀ (r : AspisRefine.Payment.PaymentRun19),
  ¬AspisRefine.Payment.HandlerSuccess19 (AspisRefine.Payment.emptyInstruction20 r)
AspisRefine.Payment.physical_observation_failed_call20 : ∀
  (committed : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Bool)
  (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (before after : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisX2.PhysicalAccountState)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x : AspisR1.LiteralTranscript.Public)
  (amount : ℕ) (destination : AspisRefine.Adapter.Address) (r : AspisRefine.Payment.PaymentRun19),
  AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
    ∃ bad,
      AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination ∧
        ¬AspisRefine.Payment.HandlerSuccess19 bad ∧
          ¬∃ inputs,
              AspisX2.pair_forest.load_terminal_inputs_v1 bad.program bad.accounts bad.data =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs)
AspisRefine.Payment.physical_observation_relabel20 : ∀
  (committed : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Bool)
  (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (before after : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisX2.PhysicalAccountState)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x y : AspisR1.LiteralTranscript.Public)
  (amount : ℕ) (destination : AspisRefine.Adapter.Address),
  AspisRefine.Payment.physicalPayout19 committed statementAt vault before after H x amount destination →
    AspisRefine.Payment.physicalPayout19 committed (fun x => y) vault before after H y amount destination
'AspisRefine.Payment.empty_instruction_load20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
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
'AspisRefine.Payment.empty_instruction_execution20' depends on axioms: [propext,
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
'AspisRefine.Payment.empty_instruction_not_success20' depends on axioms: [propext,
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
'AspisRefine.Payment.physical_observation_failed_call20' depends on axioms: [propext,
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
'AspisRefine.Payment.physical_observation_relabel20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
```

