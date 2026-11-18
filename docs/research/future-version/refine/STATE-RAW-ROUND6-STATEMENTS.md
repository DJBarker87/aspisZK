# STATE-RAW round 6 — all full statements, contracts and proofs

All 28 elaborated theorem signatures, expanded new primitive contracts and AllWriteBounds9:

```text
AspisRefine.State.RawBounds6.all_source_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (source :
    AspisRefine.Pool.VaultConfig.Write6.SourceLog
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts kind log),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before log
AspisRefine.State.RawBounds6.f3_same_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)),
  exec ix before = Option.some after ∧
    ∃ kind log,
      AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log) ∧
        AspisRefine.Pool.VaultConfig.Write6.SourceLog
            AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts kind log ∧
          after = AspisRefine.Pool.Faithful31.fold u s v w before log ∧
            AspisRefine.State.Fold9.AllWriteBounds9 u s v w before log ∧
              ∀ (prior tail : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
                (account : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
                (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
                (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
                log = prior ++ AspisRefine.Pool.Combined30.Entry.WRITE account start stop bytes answer :: tail →
                  after =
                    AspisRefine.Pool.Faithful31.fold u s v w
                      (w account start stop bytes (AspisRefine.Pool.Faithful31.fold u s v w before prior)) tail
AspisRefine.State.RawCheckpoint6.checkpoint_length6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (before : AspisX2.PhysicalAccountState) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : AspisX2.processor.FreshPdaPreparationV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (created : Option AspisX2.account_write.AccountCopyV1) (checkpoint : AspisX2.solana_account_info.AccountInfo)
  (input :
    accounts.index_usize AspisX2.pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = Aeneas.Std.Result.ok checkpoint)
  (rent : AspisX2.solana_rent.Rent) (len : Aeneas.Std.Usize)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (creation :
    AspisX2.pair_forest.create_checkpoint_account_if_needed_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        pool accounts plan prep (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok created, a, calls))
  (zeroed :
    AspisX2.pair_forest.checkpoint_zeroed_data_len_v1 pool checkpoint created rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len)),
  ↑len =
    (↑(AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              checkpoint.key).copied_data.deref).length
AspisRefine.State.RawCheckpoint6.checkpoint_master_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : AspisX2.processor.FreshPdaPreparationV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (created : Option AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.pair_forest.create_checkpoint_account_if_needed_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        pool accounts plan prep (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok created, a, calls))
  (master : AspisX2.solana_account_info.AccountInfo),
  accounts.index_usize 0#usize = Aeneas.Std.Result.ok master →
    AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls) master.key =
      before master.key
AspisRefine.State.RawCheckpoint6.checkpoint_computed_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.checkpointTrace
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts data rent r
        [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before out
AspisRefine.State.RawDeposit6.prepared_copy_length6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (before : AspisX2.PhysicalAccountState) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane current : AspisX2.solana_account_info.AccountInfo) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (rent : AspisX2.solana_rent.Rent) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (writable : Aeneas.Std.Usize) (created : Option Aeneas.Std.Usize)
  (currentIndex : accounts.index_usize 2#usize = Aeneas.Std.Result.ok current)
  (h :
    AspisX2.pair_forest.prepare_deposit_writable_page_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        pool accounts lane current mode rent (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (writable, created), a, calls))
  (n : Aeneas.Std.Usize),
  created = Option.some n →
    ∀ (target : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize writable = Aeneas.Std.Result.ok target →
        ↑n =
          (↑(AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
                    target.key).copied_data.deref).length
AspisRefine.State.RawDeposit6.prepared_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (lane current : AspisX2.solana_account_info.AccountInfo) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (rent : AspisX2.solana_rent.Rent) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (writable : Aeneas.Std.Usize) (created : Option Aeneas.Std.Usize)
  (currentIndex : accounts.index_usize 2#usize = Aeneas.Std.Result.ok current)
  (h :
    AspisX2.pair_forest.prepare_deposit_writable_page_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        pool accounts lane current mode rent (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (writable, created), a, calls)),
  (∀ (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
      ↑i < 2 →
        accounts.index_usize i = Aeneas.Std.Result.ok account →
          AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              account.key =
            before account.key) ∧
    (created = Option.none → calls = [])
AspisRefine.State.RawDeposit6.deposit_plan_prefix6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.DepositInputsV1)
  (start count : Aeneas.Std.Usize) (plan : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
  ↑i < ↑start →
    accounts.index_usize i = Aeneas.Std.Result.ok account → ¬AspisX2.instructionWritable plan.instruction account.key
AspisRefine.State.RawDeposit6.deposit_plan_unique6 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.DepositInputsV1)
  (start count : Aeneas.Std.Usize) (plan : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan)),
  AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
AspisRefine.State.RawDeposit6.selected_page_prefix6 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (la current : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (sequence : Aeneas.Std.U64)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (start count : Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (mode, start, count))),
  ↑(AspisRefine.Pool.VaultConfig.Write6.selected_deposit_page mode) < ↑start ∧ 2 ≤ ↑start
AspisRefine.State.RawDeposit6.deposit_settlement_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (frame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.DepositInputsV1) (start count : Aeneas.Std.Usize)
  (plan : AspisX2.vault.LegacyDepositTransferPlanV1)
  (planned :
    AspisX2.pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.settle_deposit_transfer_v1Trace
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 r accounts start plan
        initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out))
  (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
  ↑i < ↑start →
    accounts.index_usize i = Aeneas.Std.Result.ok account →
      AspisRefine.Pool.Faithful31.fold u s v w before out account.key =
        AspisRefine.Pool.Faithful31.fold u s v w before initial account.key
@AspisRefine.State.RawDeposit6.deposit_stage_lengths6 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (writable : Aeneas.Std.Usize)
  (created : Option Aeneas.Std.Usize) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (inputs : AspisX2.pair_forest.DepositInputsV1)
  (laneLength :
    ∀ (la : AspisX2.solana_account_info.AccountInfo) (ll : Aeneas.Std.Usize),
      accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok la →
        AspisX2.pair_forest.account_data_len_v1 la = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ll) →
          ↑ll = (↑(AspisRefine.Pool.Faithful31.fold u s v w before initial la.key).copied_data.deref).length)
  (pageLength :
    ∀ (a : AspisX2.solana_account_info.AccountInfo) (n index : Aeneas.Std.Usize)
      (la : AspisX2.solana_account_info.AccountInfo) (pw : AspisX2.pair_forest.RootPageWriteV1)
      (pe : AspisX2.error.PoolV1ProgramError),
      accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok la →
        AspisX2.pair_forest.deposit_page_write_v1 mode writable la.key inputs = Aeneas.Std.Result.ok (index, pw, pe) →
          accounts.index_usize index = Aeneas.Std.Result.ok a →
            AspisX2.pair_forest.created_or_account_data_len_v1 created a =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok n) →
              ↑n = (↑(AspisRefine.Pool.Faithful31.fold u s v w before initial a.key).copied_data.deref).length)
  (h :
    AspisRefine.State.Log5.depositWrites accounts writable created mode inputs initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ xs,
    out = initial ++ xs ∧
      AspisRefine.State.Fold9.CheckedWrites9 w (AspisRefine.Pool.Faithful31.fold u s v w before initial) xs
AspisRefine.State.RawDeposit6.deposit_computed_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.depositTrace
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts data rent r
        [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before out
AspisRefine.State.RawRetained6.pda_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (before : AspisX2.PhysicalAccountState) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (size : Aeneas.Std.Usize) (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (h :
    AspisX2.processor.create_or_allocate_pda_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        (r, initial) payer payerOwner target system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
AspisRefine.State.RawRetained6.pda_copy_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s) (before : AspisX2.PhysicalAccountState)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (size : Aeneas.Std.Usize)
  (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        (r, initial) payer target system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
AspisRefine.State.RawInitialize6.lane_retained6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (plan : AspisX2.pair_forest.InitializePlanV1) (lane : Aeneas.Std.Usize) (bound : ↑lane < 8)
  (payerIn payerOut : Option solana_pubkey.Pubkey) (created : Option AspisX2.account_write.AccountCopyV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisX2.pair_forest.create_initialize_lane_if_needed_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        pool accounts plan lane payerIn (r, initial) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (payerOut, created), a, out)),
  (∀ (slot : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize slot = Aeneas.Std.Result.ok account →
        ↑slot ≠ 12 →
          ↑slot ≠ ↑lane + 1 →
            AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out)
                account.key =
              AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial)
                account.key) ∧
    (∀ (account : AspisX2.solana_account_info.AccountInfo),
        accounts.index_usize (Aeneas.Std.Usize.wrapping_add 1#usize lane) = Aeneas.Std.Result.ok account →
          ∀ (copy : AspisX2.account_write.AccountCopyV1),
            created = Option.some copy →
              AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out)
                  account.key =
                copy) ∧
      (created = Option.none → out = initial)
AspisRefine.State.RawInitialize6.initialize_computed_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.initializeTrace
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts data rent r
        [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before out
AspisRefine.State.RawInitialize6.initialize_retained_copies6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (plan : AspisX2.pair_forest.InitializePlanV1) (created : AspisX2.pair_forest.InitializeCreatedV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisX2.pair_forest.create_initialize_accounts_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        pool accounts plan (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok created, a, calls))
  (slot : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo)
  (copied : Option AspisX2.account_write.AccountCopyV1),
  ↑slot < 9 →
    accounts.index_usize slot = Aeneas.Std.Result.ok account →
      created.created.index_usize slot = Aeneas.Std.Result.ok copied →
        match copied with
        | Option.none =>
          AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              account.key =
            before account.key
        | Option.some copy =>
          AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              account.key =
            copy
AspisRefine.State.RawRetained6.owner_copy_endpoint6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (before : AspisX2.PhysicalAccountState) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (size : Aeneas.Std.Usize) (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_owner_and_account_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        (r, initial) payer payerOwner target system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (owner, copy), a, out)),
  AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) target.key =
    copy
AspisRefine.State.RawRetained6.raw_invoke6 : ∀ (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke r ix infos =
      Aeneas.Std.Result.ok (answer, a)),
  AspisX2.solana_program.program.invoke ix infos = Aeneas.Std.Result.ok answer
AspisRefine.State.RawRetained6.raw_invoke_signed6 : ∀ (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8)))
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed r ix infos seeds =
      Aeneas.Std.Result.ok (answer, a)),
  AspisX2.solana_program.program.invoke_signed ix infos seeds = Aeneas.Std.Result.ok answer
AspisRefine.State.RawRetained6.raw_invoke_copy_v16 : ∀ (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (ci : Aeneas.Std.Usize)
  (answer : Aeneas.Std.core.result.Result AspisX2.account_write.AccountCopyV1 AspisX2.solana_program_error.ProgramError)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1 r ix infos ci =
      Aeneas.Std.Result.ok (answer, a)),
  AspisX2.account_write.invoke_copy_v1 ix infos ci = Aeneas.Std.Result.ok answer
AspisRefine.State.RawRetained6.raw_invoke_copy_two_v16 : ∀ (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (ci di : Aeneas.Std.Usize)
  (answer :
    Aeneas.Std.core.result.Result (AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 r ix infos ci
        di =
      Aeneas.Std.Result.ok (answer, a)),
  AspisX2.account_write.invoke_copy_two_v1 ix infos ci di = Aeneas.Std.Result.ok answer
AspisRefine.State.RawRetained6.raw_invoke_signed_copy_v16 : ∀ (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (ci : Aeneas.Std.Usize)
  (answer : Aeneas.Std.core.result.Result AspisX2.account_write.AccountCopyV1 AspisX2.solana_program_error.ProgramError)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos
        seeds ci =
      Aeneas.Std.Result.ok (answer, a)),
  AspisX2.account_write.invoke_signed_copy_v1 ix infos seeds ci = Aeneas.Std.Result.ok answer
AspisRefine.State.RawRetained6.raw_invoke_signed_copy_owner_and_account_v16 : ∀
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (oi ci : Aeneas.Std.Usize)
  (answer :
    Aeneas.Std.core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
      AspisX2.solana_program_error.ProgramError)
  (h :
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1
        r ix infos seeds oi ci =
      Aeneas.Std.Result.ok (answer, a)),
  AspisX2.account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci = Aeneas.Std.Result.ok answer
@AspisRefine.State.RawRetained6.continued6 : ∀ {A : Type}
  (answer : Aeneas.Std.core.result.Result A AspisX2.solana_program_error.ProgramError) (value : A)
  (h :
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch answer =
      Aeneas.Std.Result.ok (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue value)),
  answer = Aeneas.Std.core.result.Result.Ok value
AspisRefine.State.RawRetained6.owner_copy_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s) (before : AspisX2.PhysicalAccountState)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (size : Aeneas.Std.Usize) (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_owner_and_account_v1
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        (r, initial) payer payerOwner target system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (owner, copy), a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
AspisRefine.State.RawRetained6.vault_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u) (before : AspisX2.PhysicalAccountState)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (pool master : solana_pubkey.Pubkey) (mint target token payer system : AspisX2.solana_account_info.AccountInfo)
  (payerOwner : solana_pubkey.Pubkey) (prep : AspisX2.processor.VaultPreparationV1)
  (h :
    AspisX2.processor.initialize_vault_account
        (AspisRefine.Pool.Logged28.logged
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
        (r, initial) pool master mint target token payer payerOwner system prep =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
def AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 : (post : AspisX2.SignedInvocationPostState) → Prop :=
fun post =>
  ∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
    (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (oi ci : Aeneas.Std.Usize)
    (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1)
    (account : AspisX2.solana_account_info.AccountInfo) (before : AspisX2.PhysicalAccountState),
    AspisX2.account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (owner, copy)) →
      infos.index_usize ci = Aeneas.Std.Result.ok account → post ix infos seeds before account.key = copy
def AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 : (post : AspisX2.SignedInvocationPostState) → Prop :=
fun post =>
  ∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
    (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (oi ci : Aeneas.Std.Usize)
    (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1) (before : AspisX2.PhysicalAccountState),
    AspisX2.account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (owner, copy)) →
      ∀ (key : solana_pubkey.Pubkey), ¬AspisX2.instructionWritable ix key → post ix infos seeds before key = before key
def AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 : (post : AspisX2.InvocationPostState) → Prop :=
fun post =>
  (∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
      (ci : Aeneas.Std.Usize) (copy : AspisX2.account_write.AccountCopyV1) (before : AspisX2.PhysicalAccountState),
      AspisX2.account_write.invoke_copy_v1 ix infos ci = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy) →
        ∀ (key : solana_pubkey.Pubkey), ¬AspisX2.instructionWritable ix key → post ix infos before key = before key) ∧
    ∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
      (ci di : Aeneas.Std.Usize) (copy other : AspisX2.account_write.AccountCopyV1)
      (before : AspisX2.PhysicalAccountState),
      AspisX2.account_write.invoke_copy_two_v1 ix infos ci di =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (copy, other)) →
        ∀ (key : solana_pubkey.Pubkey), ¬AspisX2.instructionWritable ix key → post ix infos before key = before key
def AspisContracts.SdkInstructionBuilders.unseededWritable6 : Prop :=
(∀ (payer target : solana_pubkey.Pubkey) (amount space : Aeneas.Std.U64) (owner : solana_pubkey.Pubkey)
    (ix : AspisX2.solana_instruction.Instruction),
    AspisX2.solana_system_interface.instruction.create_account payer target amount space owner =
        Aeneas.Std.Result.ok ix →
      ∀ (key : solana_pubkey.Pubkey), AspisX2.instructionWritable ix key → key = payer ∨ key = target) ∧
  (∀ (target : solana_pubkey.Pubkey) (space : Aeneas.Std.U64) (ix : AspisX2.solana_instruction.Instruction),
      AspisX2.solana_system_interface.instruction.allocate target space = Aeneas.Std.Result.ok ix →
        ∀ (key : solana_pubkey.Pubkey), AspisX2.instructionWritable ix key → key = target) ∧
    ∀ (target owner : solana_pubkey.Pubkey) (ix : AspisX2.solana_instruction.Instruction),
      AspisX2.solana_system_interface.instruction.assign target owner = Aeneas.Std.Result.ok ix →
        ∀ (key : solana_pubkey.Pubkey), AspisX2.instructionWritable ix key → key = target
def AspisRefine.State.Fold9.AllWriteBounds9 : {R : Type} →
  (u : AspisX2.InvocationPostState) →
    (s : AspisX2.SignedInvocationPostState) →
      (v : AspisX2.InvocationPostState) →
        (post : AspisX2.WriteDataPostState) →
          (before : AspisX2.PhysicalAccountState) → (log : List (AspisRefine.Pool.Combined30.Entry R)) → Prop :=
fun {R} u s v post before log =>
  ∀ (prior tail : List (AspisRefine.Pool.Combined30.Entry R)) (a : AspisX2.solana_account_info.AccountInfo)
    (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
    (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
    log = prior ++ AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer :: tail →
      answer = Aeneas.Std.core.result.Result.Ok () ∧
        ↑start ≤ ↑stop ∧
          ↑stop - ↑start = (↑bytes).length ∧
            ↑stop ≤ (↑(AspisRefine.Pool.Faithful31.fold u s v post before prior a.key).copied_data.deref).length ∧
              AspisX2.account_write.write_account_data_v1 a start stop bytes =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
```

## Source and axiom ledger

### AspisStateRawAudit6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawAudit6.lean`, SHA256 `f2f69301abea4be5c2dd1e993844cbfbdf090533b0b3be9ed6a8752269d70027`, attempt `STATE-RAW-r6-AspisStateRawAudit6-1794995744440300000`.

Declarations: .

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawBounds6

/-! Full signatures and primitive contract expansion for the round-6 ledger.
Axiom inventories are printed once in the defining source modules. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @AspisRefine.State.RawBounds6.all_source_bounds6
#check @AspisRefine.State.RawBounds6.f3_same_frame6
#check @AspisRefine.State.RawCheckpoint6.checkpoint_length6
#check @AspisRefine.State.RawCheckpoint6.checkpoint_master_frame6
#check @AspisRefine.State.RawCheckpoint6.checkpoint_computed_bounds6
#check @AspisRefine.State.RawDeposit6.prepared_copy_length6
#check @AspisRefine.State.RawDeposit6.prepared_frame6
#check @AspisRefine.State.RawDeposit6.deposit_plan_prefix6
#check @AspisRefine.State.RawDeposit6.deposit_plan_unique6
#check @AspisRefine.State.RawDeposit6.selected_page_prefix6
#check @AspisRefine.State.RawDeposit6.deposit_settlement_frame6
#check @AspisRefine.State.RawDeposit6.deposit_stage_lengths6
#check @AspisRefine.State.RawDeposit6.deposit_computed_bounds6
#check @AspisRefine.State.RawRetained6.pda_frame6
#check @AspisRefine.State.RawRetained6.pda_copy_frame6
#check @AspisRefine.State.RawInitialize6.lane_retained6
#check @AspisRefine.State.RawInitialize6.initialize_computed_bounds6
#check @AspisRefine.State.RawInitialize6.initialize_retained_copies6
#check @AspisRefine.State.RawRetained6.owner_copy_endpoint6
#check @AspisRefine.State.RawRetained6.raw_invoke6
#check @AspisRefine.State.RawRetained6.raw_invoke_signed6
#check @AspisRefine.State.RawRetained6.raw_invoke_copy_v16
#check @AspisRefine.State.RawRetained6.raw_invoke_copy_two_v16
#check @AspisRefine.State.RawRetained6.raw_invoke_signed_copy_v16
#check @AspisRefine.State.RawRetained6.raw_invoke_signed_copy_owner_and_account_v16
#check @AspisRefine.State.RawRetained6.continued6
#check @AspisRefine.State.RawRetained6.owner_copy_frame6
#check @AspisRefine.State.RawRetained6.vault_frame6
#print AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6
#print AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6
#print AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6
#print AspisContracts.SdkInstructionBuilders.unseededWritable6
#print AspisRefine.State.Fold9.AllWriteBounds9
```

### AspisStateRawBounds6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawBounds6.lean`, SHA256 `e0bd380f404c8669067a32c49f2e386d67158fae6160cc3a8f5bc33293a90885`, attempt `STATE-RAW-r6-AspisStateRawBounds6-1794995661717444000`.

Declarations: `all_source_bounds6` :19, `f3_same_frame6` :74.

Compiled output / axiom audit:

```text
AspisRefine.State.RawBounds6.all_source_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (source : AspisRefine.Pool.VaultConfig.Write6.SourceLog solana pool accounts kind log),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before log
AspisRefine.State.RawBounds6.f3_same_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)),
  exec ix before = Option.some after ∧
    ∃ kind log,
      AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log) ∧
        AspisRefine.Pool.VaultConfig.Write6.SourceLog solana pool accounts kind log ∧
          after = AspisRefine.Pool.Faithful31.fold u s v w before log ∧
            AspisRefine.State.Fold9.AllWriteBounds9 u s v w before log ∧
              ∀ (prior tail : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
                (account : AspisX2.solana_account_info.AccountInfo), ⋯
'AspisRefine.State.RawBounds6.all_source_bounds6' depends on axioms: [propext,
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
'AspisRefine.State.RawBounds6.f3_same_frame6' depends on axioms: [propext,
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
import AspisStateRawInitializeBounds6
import AspisStateRawCheckpointJoin6
import AspisStateRawDepositJoin6

/-! F3 on one raw complete frame. Every numeric bound is derived from that
frame's computed source log. No observation-carrier bridge, assumed retained
length, stage SDK snapshot, or whole-handler preservation premise is used.
F4 target exclusion and the marker/sequence theorem remain separate. -/
noncomputable section
namespace AspisRefine.State.RawBounds6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Source composition for the actual four handlers. The ASQ8 branch cites
STATE round 9's accepted terminal theorem unchanged. -/
theorem all_source_bounds6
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
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (kind : HandlerKind) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (source : SourceLog solana pool accounts kind log) :
    AllWriteBounds9 u s v w before log := by
  cases source with
  | «initialize» data rent r a log h =>
    exact AspisRefine.State.RawInitialize6.initialize_computed_bounds6 eqRow clone builders metas transfer
      u s v w ur sr ownerFrame unsignedCopy ownerVisible writeBoundary before borrow pool accounts data rent r a log h
  | checkpoint data rent r a log h =>
    exact AspisRefine.State.RawCheckpoint6.checkpoint_computed_bounds6 eqRow clone builders transfer
      createExecute createBoundary u s v w ur sr createFrame createVisible writeBoundary before borrow pool accounts
      data rent r a log h
  | deposit data rent r a log h =>
    exact AspisRefine.State.RawDeposit6.deposit_computed_bounds6 eqRow clone builders metas transfer createExecute
      createBoundary u s v w ur sr createFrame unsignedCopy createVisible writeBoundary before borrow pool accounts
      data rent r a log h
  | terminal data slot rent r a log h =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bounds⟩ := terminal_computed_write_bounds9 eqRow clone metas createExecute
      createBoundary u s createVisible createMeta allocateMeta assignMeta transfer ur sr createFrame invoke v
      verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame w writeBoundary before borrow pool accounts
      data slot rent r a log h
    exact bounds

/-- The SAME successful raw Pool constructor supplies source inputs, success,
computed log and physical endpoint. For every actual source WRITE split, its
bounds use the fold of the exact prefix; the suffix equation uses that SAME
predecessor. Completeness/faithfulness/outcome are the unchanged adopted rows. -/
theorem f3_same_frame6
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
      (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    ∃ kind log, processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      SourceLog solana pool accounts kind log ∧
      after = fold u s v w before log ∧ AllWriteBounds9 u s v w before log ∧
      ∀ prior tail account start stop bytes answer,
        log = prior ++ .WRITE account start stop bytes answer :: tail →
        after = fold u s v w
          (w account start stop bytes (fold u s v w before prior)) tail := by
  obtain ⟨_,log,computed⟩ := outcome program rfl
  obtain ⟨kind,source⟩ := AspisRefine.State.RawSource4.process_source4 pool accounts ix.data.slice log computed
  have endpoint : after = fold u s v w before log := faithful rfl log computed
  have bounds := all_source_bounds6 eqRow clone builders metas createMeta allocateMeta assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible invoke verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow pool accounts kind log source
  refine ⟨complete.2.1,kind,log,computed,source,endpoint,bounds,?_⟩
  intro prior tail account start stop bytes answer split
  rw [endpoint,split]
  exact AspisRefine.State.RawWriteStage5.write_position5 u s v w before prior tail account start stop bytes answer

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @all_source_bounds6
#check @f3_same_frame6
#print axioms all_source_bounds6
#print axioms f3_same_frame6
end AspisRefine.State.RawBounds6
end
```

### AspisStateRawCheckpoint6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCheckpoint6.lean`, SHA256 `49ff855a34f8ca062343b86f76ea83cbc2ae116d02463f5ae6217c32c6f7cf5b`, attempt `STATE-RAW-r6-AspisStateRawCheckpoint6-1794995176553649000`.

Declarations: `checkpoint_length6` :16, `checkpoint_master_frame6` :88.

Compiled output / axiom audit:

```text
AspisRefine.State.RawCheckpoint6.checkpoint_master_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : AspisX2.processor.FreshPdaPreparationV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (created : Option AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.pair_forest.create_checkpoint_account_if_needed_v1 (AspisRefine.Pool.Logged28.logged solana) pool accounts
        plan prep (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok created, a, calls))
  (master : AspisX2.solana_account_info.AccountInfo),
  accounts.index_usize 0#usize = Aeneas.Std.Result.ok master →
    AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls) master.key =
      before master.key
'AspisRefine.State.RawCheckpoint6.checkpoint_master_frame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
AspisRefine.State.RawCheckpoint6.checkpoint_length6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (before : AspisX2.PhysicalAccountState) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : AspisX2.processor.FreshPdaPreparationV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (created : Option AspisX2.account_write.AccountCopyV1) (checkpoint : AspisX2.solana_account_info.AccountInfo)
  (input :
    accounts.index_usize AspisX2.pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = Aeneas.Std.Result.ok checkpoint)
  (rent : AspisX2.solana_rent.Rent) (len : Aeneas.Std.Usize)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (creation :
    AspisX2.pair_forest.create_checkpoint_account_if_needed_v1 (AspisRefine.Pool.Logged28.logged solana) pool accounts
        plan prep (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok created, a, calls))
  (zeroed :
    AspisX2.pair_forest.checkpoint_zeroed_data_len_v1 pool checkpoint created rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len)),
  ↑len =
    (↑(AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              checkpoint.key).copied_data.deref).length
'AspisRefine.State.RawCheckpoint6.checkpoint_length6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawFrames6
import AspisStateRawWriteStage5

/-! AS8C creation-to-WRITE length join. All equations retain the actual
source log prefix; no created-length equality is a hypothesis. -/
noncomputable section
namespace AspisRefine.State.RawCheckpoint6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.State.RawPdaCopy5 AspisRefine.State.RawWriteStage5
open AspisRefine.State.RawRetained6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The absent-copy branch reads the physical SDK state. The present-copy
branch reads the refreshed CPI copy proved at its exact folded post-state. -/
theorem checkpoint_length6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (prep : processor.FreshPdaPreparationV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (created : Option account_write.AccountCopyV1)
    (checkpoint : solana_account_info.AccountInfo)
    (input : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok checkpoint)
    (rent : solana_rent.Rent) (len : Usize)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (creation : pair_forest.create_checkpoint_account_if_needed_v1 (logged solana) pool accounts
      plan prep (r,[]) = .ok (.Ok created,(a,calls)))
    (zeroed : pair_forest.checkpoint_zeroed_data_len_v1 pool checkpoint created rent = .ok (.Ok len)) :
    len.val = (fold u s v w before (calls.map Entry.pool) checkpoint.key).copied_data.deref.val.length := by
  cases created with
  | none =>
    have empty : calls = [] := by
      unfold pair_forest.create_checkpoint_account_if_needed_v1 at creation
      trace_steps creation
      all_goals
        have he := Result.ok_injective creation
        cases he
        rfl
    rw [empty]
    unfold pair_forest.checkpoint_zeroed_data_len_v1 at zeroed
    trace_steps zeroed
    all_goals exact account_data_length _ borrow checkpoint len (by assumption)
  | some copy =>
    unfold pair_forest.create_checkpoint_account_if_needed_v1 at creation
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at creation
    trace_steps creation
    all_goals
      try casesm* _ × _
      have he := Result.ok_injective creation
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      have same : ∃ payer target system size seeds answer,
          Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok target ∧
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer target system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) := by
        exact ⟨_,_,_,_,_,_,by assumption,by assumption,by assumption⟩
      obtain ⟨payer,target,system,size,seeds,answer,index,call,branch⟩ := same
      have answerEq : answer = .Ok copy := by
        cases answer with
        | Ok c =>
          have eq : c = copy := by simpa only [core.result.Result.Insts.CoreOpsTry.branch,Result.ok.injEq,
            core.ops.control_flow.ControlFlow.Continue.injEq] using branch
          exact congrArg core.result.Result.Ok eq
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
      rw [answerEq] at call
      have eq := Result.ok_injective (index.symm.trans input)
      subst target
      have copied := pda_copy_endpoint5 clone execute boundary u s v w visible before r a [] calls
        payer checkpoint system size pool seeds copy call
      unfold pair_forest.checkpoint_zeroed_data_len_v1 at zeroed
      trace_steps zeroed
      all_goals
        have he := Result.ok_injective zeroed
        cases he
        rw [copied]
        simp only [alloc.vec.Vec.len,alloc.vec.Vec.deref,Usize.ofNatCore_val_eq,Slice.from_val]

theorem checkpoint_master_frame6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : processor.FreshPdaPreparationV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (created : Option account_write.AccountCopyV1)
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged solana) pool accounts plan prep (r,[]) =
      .ok (.Ok created,(a,calls))) :
    ∀ master, Slice.index_usize accounts 0#usize = .ok master →
      fold u s v w before (calls.map Entry.pool) master.key = before master.key := by
  intro master hm
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    first
    | solve | simp [fold]
    | have source : ∃ payer target system size seeds copy answer,
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer target system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) ∧
          Slice.index_usize accounts 10#usize = .ok payer ∧
          Slice.index_usize accounts 9#usize = .ok target := by
        exact ⟨_,_,_,_,_,_,_,by assumption,by assumption,by
          simpa only [pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX] using
            (by assumption : Slice.index_usize accounts pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX = .ok _),by
          simpa only [pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX] using
            (by assumption : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok _)⟩
      obtain ⟨payer,target,system,size,seeds,copy,answer,hc,hb,hp,ht⟩ := source
      rw [continued6 answer copy hb] at hc
      apply pda_copy_frame6 clone builders transfer u s v w ur sr execute boundary cr before r a [] calls
        payer target system size pool seeds copy hc master.key
      · exact unique_accounts_disjoint eqRow accounts unique 0#usize 10#usize master payer (by decide) hm hp
      · exact unique_accounts_disjoint eqRow accounts unique 0#usize 9#usize master target (by decide) hm ht

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checkpoint_master_frame6
#print axioms checkpoint_master_frame6
#check @checkpoint_length6
#print axioms checkpoint_length6
end AspisRefine.State.RawCheckpoint6
end
```

### AspisStateRawCheckpointJoin6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawCheckpointJoin6.lean`, SHA256 `29926252c087c631c39a3178318d947c4f5f6a4335bf6cc390c123b0acdf62e5`, attempt `STATE-RAW-r6-AspisStateRawCheckpointJoin6-1794995613637658000`.

Declarations: `checkpoint_computed_bounds6` :32.

Compiled output / axiom audit:

```text
AspisRefine.State.RawCheckpoint6.checkpoint_computed_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.checkpointTrace solana pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before out
'AspisRefine.State.RawCheckpoint6.checkpoint_computed_bounds6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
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
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawCheckpoint6
noncomputable section
namespace AspisRefine.State.RawCheckpoint6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5 AspisRefine.State.RawWriteStage5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_checkpoint_stage6" : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``checkpointWrites do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    let answer ← whnf (← mkAppM ``Prod.fst #[returned])
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    for (n,e) in #[(`checkpoint6,args[1]!),(`master6,args[2]!),(`length6,args[3]!),(`checkpointImage6,args[4]!),
        (`masterImage6,args[5]!),(`initial6,args[6]!),(`final6,← mkAppM ``Prod.snd #[returned])] do
      let name6 := mkIdent n
      let value ← Term.exprToSyntax e
      evalTactic (← `(tactic| (let $name6 := $value)))
    return
  throwError "missing actual checkpoint WRITE stage"

theorem checkpoint_computed_bounds6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : checkpointTrace solana pool accounts data rent r [] = .ok ((.Ok (),a),out)) :
    AllWriteBounds9 u s v w before out := by
  unfold checkpointTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    name_checkpoint_stage6
    have unique : processor.require_unique_accounts accounts = .ok (.Ok ()) := by assumption
    unfold create_checkpoint_account_if_needed_v1Trace at *
    obtain ⟨pre,creation,preEq⟩ := collect_inv _ Entry.pool [] initial6 _ _ (by assumption)
    have cpLength := checkpoint_length6 clone execute boundary u s v w visible before pool accounts _ _
      r _ pre _ checkpoint6 (by assumption) rent length6 borrow creation (by assumption)
    have masterStable := checkpoint_master_frame6 eqRow clone builders transfer execute boundary u s v w ur sr cr
      before pool accounts unique _ _ r _ pre _ creation master6
      (by simpa only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX] using
        (by assumption : Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok master6))
    obtain ⟨ms,read,fc,fm,wc,wm,output⟩ := checkpoint_suffix checkpoint6 master6 length6 checkpointImage6 masterImage6 initial6 final6 (by assumption)
    have mLength : ms.val = (fold u s v w before initial6 master6.key).copied_data.deref.val.length := by
      rw [preEq]
      simp only [List.nil_append]
      rw [masterStable]
      exact account_data_length before borrow master6 ms read
    have cLength : length6.val = (fold u s v w before initial6 checkpoint6.key).copied_data.deref.val.length := by
      rw [preEq]
      simpa only [List.nil_append] using cpLength
    have checked : CheckedWrites9 (R := processor.SolanaPoolCpiRuntimeV1) w (fold u s v w before initial6)
        [.WRITE checkpoint6 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice checkpointImage6) (.Ok ()),
         .WRITE master6 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice masterImage6) (.Ok ())] := by
      apply checked_from_entry5 u s v w writeBoundary
      intro e member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · have range := range_facts _ _ _ _ fc
        exact ⟨_,_,_,_,rfl,range.1,range.2.1,by rw [← cLength]; exact range.2.2,wc⟩
      · have range := range_facts _ _ _ _ fm
        exact ⟨_,_,_,_,rfl,range.1,range.2.1,by rw [← mLength]; exact range.2.2,wm⟩
    change AllWriteBounds9 u s v w before final6
    rw [output]
    apply checked_suffix_bounds9 u s v w before initial6 _ _ checked
    rw [preEq]
    simp [List.all_map,Entry.isWrite]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checkpoint_computed_bounds6
#print axioms checkpoint_computed_bounds6
end AspisRefine.State.RawCheckpoint6
end
```

### AspisStateRawDeposit6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawDeposit6.lean`, SHA256 `787e6bbdc83f7129ce32352246582b2480e9817886ccca45e27605672bec6e73`, attempt `STATE-RAW-r6-AspisStateRawDeposit6-1794994673585220000`.

Declarations: `prepared_copy_length6` :13, `prepared_frame6` :61, `deposit_plan_prefix6` :117, `deposit_plan_unique6` :141, `selected_page_prefix6` :152, `deposit_settlement_frame6` :170.

Compiled output / axiom audit:

```text
AspisRefine.State.RawDeposit6.deposit_plan_unique6 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.DepositInputsV1)
  (start count : Aeneas.Std.Usize) (plan : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan)),
  AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.State.RawDeposit6.deposit_plan_unique6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawDeposit6.selected_page_prefix6 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (la current : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (sequence : Aeneas.Std.U64)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (start count : Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (mode, start, count))),
  ↑(AspisRefine.Pool.VaultConfig.Write6.selected_deposit_page mode) < ↑start ∧ 2 ≤ ↑start
'AspisRefine.State.RawDeposit6.selected_page_prefix6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawDeposit6.prepared_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (lane current : AspisX2.solana_account_info.AccountInfo) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (rent : AspisX2.solana_rent.Rent) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (writable : Aeneas.Std.Usize) (created : Option Aeneas.Std.Usize)
  (currentIndex : accounts.index_usize 2#usize = Aeneas.Std.Result.ok current)
  (h :
    AspisX2.pair_forest.prepare_deposit_writable_page_v1 (AspisRefine.Pool.Logged28.logged solana) pool accounts lane
        current mode rent (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (writable, created), a, calls)),
  (∀ (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
      ↑i < 2 →
        accounts.index_usize i = Aeneas.Std.Result.ok account →
          AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              account.key =
            before account.key) ∧
    (created = Option.none → calls = [])
'AspisRefine.State.RawDeposit6.prepared_frame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawDeposit6.prepared_copy_length6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (before : AspisX2.PhysicalAccountState) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane current : AspisX2.solana_account_info.AccountInfo) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (rent : AspisX2.solana_rent.Rent) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (writable : Aeneas.Std.Usize) (created : Option Aeneas.Std.Usize)
  (currentIndex : accounts.index_usize 2#usize = Aeneas.Std.Result.ok current)
  (h :
    AspisX2.pair_forest.prepare_deposit_writable_page_v1 (AspisRefine.Pool.Logged28.logged solana) pool accounts lane
        current mode rent (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (writable, created), a, calls))
  (n : Aeneas.Std.Usize),
  created = Option.some n →
    ∀ (target : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize writable = Aeneas.Std.Result.ok target →
        ↑n =
          (↑(AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
                    target.key).copied_data.deref).length
AspisRefine.State.RawDeposit6.deposit_plan_prefix6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.DepositInputsV1)
  (start count : Aeneas.Std.Usize) (plan : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
  ↑i < ↑start →
    accounts.index_usize i = Aeneas.Std.Result.ok account → ¬AspisX2.instructionWritable plan.instruction account.key
AspisRefine.State.RawDeposit6.deposit_settlement_frame6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (frame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.DepositInputsV1) (start count : Aeneas.Std.Usize)
  (plan : AspisX2.vault.LegacyDepositTransferPlanV1)
  (planned :
    AspisX2.pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.settle_deposit_transfer_v1Trace solana r accounts start plan initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out))
  (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
  ↑i < ↑start →
    accounts.index_usize i = Aeneas.Std.Result.ok account →
      AspisRefine.Pool.Faithful31.fold u s v w before out account.key =
        AspisRefine.Pool.Faithful31.fold u s v w before initial account.key
'AspisRefine.State.RawDeposit6.prepared_copy_length6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawDeposit6.deposit_plan_prefix6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawDeposit6.deposit_settlement_frame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawFrames6
import AspisVaultWriteDeposit6
import AspisStateTokenLogs9
noncomputable section
namespace AspisRefine.State.RawDeposit6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawRetained6 AspisRefine.State.RawPdaCopy5
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem prepared_copy_length6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane current : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (writable : Usize) (created : Option Usize)
    (currentIndex : Slice.index_usize accounts 2#usize = .ok current)
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged solana) pool accounts lane current mode rent
      (r,[]) = .ok (.Ok (writable,created),(a,calls))) :
    ∀ n, created = some n → ∀ target, Slice.index_usize accounts writable = .ok target →
      n.val = (fold u s v w before (calls.map Entry.pool) target.key).copied_data.deref.val.length := by
  intro n hn target ht
  cases mode <;> unfold pair_forest.prepare_deposit_writable_page_v1 at h
  all_goals trace_steps h
  all_goals try casesm* _ × _
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    first
    | solve | cases hn
    | try simp only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] at ht
      have call : ∃ payer account system size seeds copy answer index,
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer account system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) ∧
          Slice.index_usize accounts index = .ok account ∧
          Slice.index_usize accounts index = .ok target ∧
          n = alloc.vec.Vec.len copy.copied_data := by
        first
        | exact ⟨_,current,_,_,_,_,_,2#usize,by assumption,by assumption,currentIndex,ht,(Option.some.inj hn).symm⟩
        | exact ⟨_,_,_,_,_,_,_,3#usize,by assumption,by assumption,by assumption,ht,(Option.some.inj hn).symm⟩
      obtain ⟨payer,account,system,size,seeds,copy,answer,index,hc,hb,ha,htarget,hlen⟩ := call
      rw [continued6 answer copy hb] at hc
      have same : account = target := Result.ok_injective (ha.symm.trans htarget)
      subst target
      have copied := pda_copy_endpoint5 clone execute boundary u s v w visible before r a [] calls
        payer account system size pool seeds copy hc
      rw [copied,hlen]
      simp only [alloc.vec.Vec.len,alloc.vec.Vec.deref,Usize.ofNatCore_val_eq,Slice.from_val]

theorem prepared_frame6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (lane current : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (writable : Usize) (created : Option Usize)
    (currentIndex : Slice.index_usize accounts 2#usize = .ok current)
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged solana) pool accounts lane current mode rent
      (r,[]) = .ok (.Ok (writable,created),(a,calls))) :
    (∀ i account, i.val < 2 → Slice.index_usize accounts i = .ok account →
      fold u s v w before (calls.map Entry.pool) account.key = before account.key) ∧
    (created = none → calls = []) := by
  cases mode <;> unfold pair_forest.prepare_deposit_writable_page_v1 at h
  all_goals trace_steps h
  all_goals try casesm* _ × _
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    first
    | solve | simp [fold]
    | have call : ∃ payer target system size seeds copy answer pi ti,
          Slice.index_usize accounts pi = .ok payer ∧ 8 ≤ pi.val ∧
          Slice.index_usize accounts ti = .ok target ∧ 2 ≤ ti.val ∧
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer target system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) := by
        first
        | exact ⟨_,current,_,_,_,_,_,8#usize,2#usize,by assumption,by decide,currentIndex,by decide,by assumption,by assumption⟩
        | exact ⟨_,_,_,_,_,_,_,9#usize,3#usize,by assumption,by decide,by assumption,by decide,by assumption,by assumption⟩
      obtain ⟨payer,target,system,size,seeds,copy,answer,pi,ti,hp,hpi,ht,hti,hc,hb⟩ := call
      rw [continued6 answer copy hb] at hc
      refine ⟨?_,by intro impossible; cases impossible⟩
      intro i account hi ha
      apply pda_copy_frame6 clone builders transfer u s v w ur sr execute boundary cr before r a [] calls
        payer target system size pool seeds copy hc account.key
      · exact unique_accounts_disjoint eqRow accounts unique i pi account payer
          (fun eq => by have := congrArg UScalar.val eq; omega) ha hp
      · exact unique_accounts_disjoint eqRow accounts unique i ti account target
          (fun eq => by have := congrArg UScalar.val eq; omega) ha ht

/-- Deposit planning proves the writable-set exclusion of every account
strictly before token_start. This does not assume a page/Token disjointness. -/
theorem deposit_plan_prefix6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count = .ok (.Ok plan)) :
    ∀ i account, i.val < start.val → Slice.index_usize accounts i = .ok account →
      ¬ instructionWritable plan.instruction account.key := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  accepted_steps h
  all_goals
    unit_successes6
    accepted_steps h
    obtain ⟨source,target,hs,ht,_,_,hw⟩ := deposit_plan_tokens9 metas _ _ _ _ _ _ h
    obtain ⟨hsv,hsroot⟩ := range_account_index accounts _ start _ 1#usize source (by assumption) hs
    obtain ⟨htv,htroot⟩ := range_account_index accounts _ start _ 3#usize target (by assumption) ht
    intro i account hi ha writable
    have unique : processor.require_unique_accounts accounts = .ok (.Ok ()) := by assumption
    rcases (hw account.key).mp writable with same | same
    · exact unique_accounts_disjoint eqRow accounts unique i (Usize.wrapping_add start 1#usize) account source
        (fun eq => by have eqv := congrArg UScalar.val eq; scalar_tac) ha hsroot same
    · exact unique_accounts_disjoint eqRow accounts unique i (Usize.wrapping_add start 3#usize) account target
        (fun eq => by have eqv := congrArg UScalar.val eq; scalar_tac) ha htroot same

theorem deposit_plan_unique6
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count = .ok (.Ok plan)) :
    processor.require_unique_accounts accounts = .ok (.Ok ()) := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  accepted_steps h
  all_goals
    unit_successes6
    assumption

theorem selected_page_prefix6
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (la current : solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (mode : pair_forest.PairForestDepositPageModeV1) (start count : Usize)
    (h : pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence = .ok (.Ok (mode,start,count))) :
    (selected_deposit_page mode).val < start.val ∧ 2 ≤ start.val := by
  unfold pair_forest.select_deposit_page_mode_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    have he := Result.ok_injective h
    cases he
    simp only [selected_deposit_page,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX,UScalar.ofNatCore_val_eq]
    decide

/-- The actual settlement log's physical frame, with its initial prefix
retained and its unsigned copy-two call derived from source success. -/
theorem deposit_settlement_frame6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (frame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (planned : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count = .ok (.Ok plan))
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : settle_deposit_transfer_v1Trace solana r accounts start plan initial = .ok ((.Ok (),a),out)) :
    ∀ i account, i.val < start.val → Slice.index_usize accounts i = .ok account →
      fold u s v w before out account.key = fold u s v w before initial account.key := by
  obtain ⟨mint,source,authority,target,program,sa,va,_,_,call,logEq⟩ :=
    deposit_computed_token_indices9 clone solana r a accounts start plan initial out h
  intro i account hi ha
  rw [logEq]
  simp only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
  exact frame.2 _ _ _ _ _ _ _ (raw_invoke_copy_two_v16 _ _ _ _ _ _ _ call)
    account.key (deposit_plan_prefix6 eqRow metas pool accounts inputs start count plan planned i account hi ha)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_plan_unique6
#print axioms deposit_plan_unique6
#check @selected_page_prefix6
#print axioms selected_page_prefix6
#check @prepared_frame6
#print axioms prepared_frame6
#check @prepared_copy_length6
#check @deposit_plan_prefix6
#check @deposit_settlement_frame6
#print axioms prepared_copy_length6
#print axioms deposit_plan_prefix6
#print axioms deposit_settlement_frame6
end AspisRefine.State.RawDeposit6
end
```

### AspisStateRawDepositBounds6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawDepositBounds6.lean`, SHA256 `bf232a6fedd5cf9a469b154220eb9b1c235efe95bcbf2495edf835cfd96f627d`, attempt `STATE-RAW-r6-AspisStateRawDepositBounds6-1794994827692431000`.

Declarations: `deposit_stage_lengths6` :9.

Compiled output / axiom audit:

```text
@AspisRefine.State.RawDeposit6.deposit_stage_lengths6 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (writable : Aeneas.Std.Usize)
  (created : Option Aeneas.Std.Usize) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (inputs : AspisX2.pair_forest.DepositInputsV1)
  (laneLength :
    ∀ (la : AspisX2.solana_account_info.AccountInfo) (ll : Aeneas.Std.Usize),
      accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok la →
        AspisX2.pair_forest.account_data_len_v1 la = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ll) →
          ↑ll = (↑(AspisRefine.Pool.Faithful31.fold u s v w before initial la.key).copied_data.deref).length)
  (pageLength :
    ∀ (a : AspisX2.solana_account_info.AccountInfo) (n index : Aeneas.Std.Usize)
      (la : AspisX2.solana_account_info.AccountInfo) (pw : AspisX2.pair_forest.RootPageWriteV1)
      (pe : AspisX2.error.PoolV1ProgramError),
      accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok la →
        AspisX2.pair_forest.deposit_page_write_v1 mode writable la.key inputs = Aeneas.Std.Result.ok (index, pw, pe) →
          accounts.index_usize index = Aeneas.Std.Result.ok a →
            AspisX2.pair_forest.created_or_account_data_len_v1 created a =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok n) →
              ↑n = (↑(AspisRefine.Pool.Faithful31.fold u s v w before initial a.key).copied_data.deref).length)
  (h :
    AspisRefine.State.Log5.depositWrites accounts writable created mode inputs initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ xs,
    out = initial ++ xs ∧
      AspisRefine.State.Fold9.CheckedWrites9 w (AspisRefine.Pool.Faithful31.fold u s v w before initial) xs
'AspisRefine.State.RawDeposit6.deposit_stage_lengths6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawDeposit6
import AspisStateRawWriteStage5
noncomputable section
namespace AspisRefine.State.RawDeposit6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
theorem deposit_stage_lengths6 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState) (initial out : List (Entry R))
    (accounts : Slice solana_account_info.AccountInfo) (writable : Usize)
    (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1)
    (laneLength : ∀ la ll,
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) →
      ll.val = (fold u s v w before initial la.key).copied_data.deref.val.length)
    (pageLength : ∀ a n index la pw pe,
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
      pair_forest.deposit_page_write_v1 mode writable la.key inputs = .ok (index,pw,pe) →
      Slice.index_usize accounts index = .ok a →
      pair_forest.created_or_account_data_len_v1 created a = .ok (.Ok n) →
      n.val = (fold u s v w before initial a.key).copied_data.deref.val.length)
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (),out)) :
    ∃ xs, out = initial ++ xs ∧ CheckedWrites9 w (fold u s v w before initial) xs := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    have sourceFacts : ∃ la le pa pw ll pl,
        rootWrites pa pw (initial ++ [.WRITE la 0#usize le
          (Array.to_slice inputs.next_lane_image) (.Ok ())]) = .ok (.Ok (),out) ∧
        pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
        pair_forest.created_or_account_data_len_v1 created pa = .ok (.Ok pl) ∧
        pair_forest.write_range_fits_v1 ll 0#usize le
          (Slice.len (Array.to_slice inputs.next_lane_image)) = .ok true ∧
        pair_forest.root_page_write_fits_v1 pw pl = .ok true ∧
        account_write.write_account_data_v1 la 0#usize le
          (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
        pl.val = (fold u s v w before initial pa.key).copied_data.deref.val.length ∧
        Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la := by
      refine ⟨_,_,_,_,_,_,h,by assumption,by assumption,by assumption,by assumption,by assumption,?_,by assumption⟩
      exact pageLength _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
    obtain ⟨la,le,a,pw,ll,pl,rootCall9,read,pageRead,fit,pageFit,laneOk,plen,hla⟩ := sourceFacts
    have len := laneLength la ll hla read
    have laneCheck := checked_singleton9 (R := R) w _ la 0#usize le _ ll len fit laneOk
    have fields := AspisRefine.State.MarkerSize32.write_fields w boundary la 0#usize le
      (Array.to_slice inputs.next_lane_image) _ laneCheck.2.1 laneCheck.2.2.1 laneCheck.2.2.2.1 laneOk
    have nextLen : pl.val = (w la 0#usize le (Array.to_slice inputs.next_lane_image)
        (fold u s v w before initial) a.key).copied_data.deref.val.length :=
      plen.trans (fields a.key).2.symm
    obtain ⟨pages,pageEq,pageCheck⟩ := rootWrites_checked9 w boundary _ a pw pl nextLen
      pageFit _ _ rootCall9
    refine ⟨.WRITE la 0#usize le (Array.to_slice inputs.next_lane_image) (.Ok ()) :: pages,?_,
      laneCheck.1,laneCheck.2.1,laneCheck.2.2.1,laneCheck.2.2.2.1,laneCheck.2.2.2.2.1,pageCheck⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using pageEq

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_stage_lengths6
#print axioms deposit_stage_lengths6
end AspisRefine.State.RawDeposit6
end
```

### AspisStateRawDepositJoin6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawDepositJoin6.lean`, SHA256 `87b88461a58ffacaf1da1a2a786222d7bb050f278befafbf78dab103945da6b1`, attempt `STATE-RAW-r6-AspisStateRawDepositJoin6-1794996177853153000`.

Declarations: `deposit_computed_bounds6` :32.

Compiled output / axiom audit:

```text
AspisRefine.State.RawDeposit6.deposit_computed_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
  (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.depositTrace solana pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before out
'AspisRefine.State.RawDeposit6.deposit_computed_bounds6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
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
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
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
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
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
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawDepositBounds6
import AspisVaultWritePages6
noncomputable section
namespace AspisRefine.State.RawDeposit6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_deposit_plan6" : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``pair_forest.plan_deposit_transfer_v1 do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let answer := rhs.getAppArgs.back!
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let start ← Term.exprToSyntax lhs.getAppArgs[3]!
    let count ← Term.exprToSyntax lhs.getAppArgs[4]!
    let plan ← Term.exprToSyntax answer.getAppArgs.back!
    let sn := mkIdent `tokenStart6
    let cn := mkIdent `tokenCount6
    let pn := mkIdent `transferPlan6
    evalTactic (← `(tactic| (let $sn := $start; let $cn := $count; let $pn := $plan)))
    return
  throwError "missing actual deposit plan"

theorem deposit_computed_bounds6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : depositTrace solana pool accounts data rent r [] = .ok ((.Ok (),a),out)) :
    AllWriteBounds9 u s v w before out := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Result.ok.injEq] at *
    name_deposit_stage6 writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites
    name_deposit_plan6
    have planned : pair_forest.plan_deposit_transfer_v1 pool accounts loadedInputs tokenStart6 tokenCount6 =
      .ok (.Ok transferPlan6) := by assumption
    have unique := deposit_plan_unique6 pool accounts loadedInputs tokenStart6 tokenCount6 transferPlan6 planned
    unfold prepare_deposit_writable_page_v1Trace at *
    obtain ⟨pre,prepareSource,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    have preparedFrame := prepared_frame6 eqRow clone builders transfer execute boundary u s v w ur sr cr
      before pool accounts unique _ _ selectedMode rent _ _ pre writtenIndex createdLength
      (by simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok _)) prepareSource
    have preparedLength := prepared_copy_length6 clone execute boundary u s v w visible before pool accounts
      _ _ selectedMode rent _ _ pre writtenIndex createdLength
      (by simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok _)) prepareSource
    have preparedIndex := prepared_deposit_page_index (logged solana) pool accounts _ _ selectedMode rent
      _ _ writtenIndex createdLength prepareSource
    have selected : (selected_deposit_page selectedMode).val < tokenStart6.val ∧ 2 ≤ tokenStart6.val :=
      selected_page_prefix6 pool accounts _ _ loadedInputs.lane loadedInputs.append.root_sequence selectedMode
        tokenStart6 tokenCount6 (by assumption)
    have settled := deposit_settlement_frame6 eqRow metas clone u s v w unsignedCopy before pool accounts loadedInputs
      tokenStart6 tokenCount6 transferPlan6 planned _ _ _ initialWrites (by assumption)
    have stableLane (la : solana_account_info.AccountInfo)
        (input : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la) :
        fold u s v w before initialWrites la.key = before la.key := by
      rw [settled 1#usize la (by simp only [UScalar.ofNatCore_val_eq]; omega)
        (by simpa only [pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX] using input),preEq]
      simp only [List.nil_append]
      exact preparedFrame.1 1#usize la (by decide)
        (by simpa only [pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX] using input)
    have laneLengths : ∀ la ll,
        Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
        pair_forest.account_data_len_v1 la = .ok (.Ok ll) →
        ll.val = (fold u s v w before initialWrites la.key).copied_data.deref.val.length := by
      intro la ll input read
      rw [stableLane la input]
      exact account_data_length before borrow la ll read
    have pageLengths : ∀ pa pl pi la pw pe,
        Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
        pair_forest.deposit_page_write_v1 selectedMode writtenIndex la.key loadedInputs = .ok (pi,pw,pe) →
        Slice.index_usize accounts pi = .ok pa →
        pair_forest.created_or_account_data_len_v1 createdLength pa = .ok (.Ok pl) →
        pl.val = (fold u s v w before initialWrites pa.key).copied_data.deref.val.length := by
      intro pa pl pi la pw pe hla hpage hpa read
      have selectedIndex : pi = writtenIndex := deposit_page_write_index selectedMode writtenIndex la.key loadedInputs pi pw pe hpage
      have pageBound : pi.val < tokenStart6.val := by rw [selectedIndex,preparedIndex]; exact selected.1
      rw [settled pi pa pageBound hpa,preEq]
      simp only [List.nil_append]
      cases hc : createdLength with
      | none =>
        rw [hc] at read
        rw [preparedFrame.2 hc]
        exact account_data_length before borrow pa pl read
      | some n =>
        simp only [hc,pair_forest.created_or_account_data_len_v1] at read
        have lenEq : pl = n := (core.result.Result.Ok.inj (Result.ok_injective read)).symm
        rw [lenEq]
        exact preparedLength n hc pa (by rwa [← selectedIndex])
    obtain ⟨suffix,output,checked⟩ := deposit_stage_lengths6 u s v w writeBoundary before initialWrites finalWrites
      accounts writtenIndex createdLength selectedMode loadedInputs laneLengths pageLengths (by assumption)
    change AllWriteBounds9 u s v w before finalWrites
    rw [output]
    apply checked_suffix_bounds9 u s v w before initialWrites suffix _ checked
    unfold settle_deposit_transfer_v1Trace at *
    obtain ⟨post,_,postEq⟩ := collect_inv _ Entry.pool _ initialWrites _ _ (by assumption)
    rw [postEq,preEq]
    simp [List.all_append,List.all_map,Entry.isWrite]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_computed_bounds6
#print axioms deposit_computed_bounds6
end AspisRefine.State.RawDeposit6
end
```

### AspisStateRawFrames6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawFrames6.lean`, SHA256 `3f796ae321a8d65795c5f9c24b83c880c361c71652fc191d69c552f1e8ab7b84`, attempt `STATE-RAW-r6-AspisStateRawFrames6-1794990353011608000`.

Declarations: `pda_frame6` :8, `pda_copy_frame6` :60.

Compiled output / axiom audit:

```text
AspisRefine.State.RawRetained6.pda_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (before : AspisX2.PhysicalAccountState) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (size : Aeneas.Std.Usize) (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (h :
    AspisX2.processor.create_or_allocate_pda_v1 (AspisRefine.Pool.Logged28.logged solana) (r, initial) payer payerOwner
        target system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
AspisRefine.State.RawRetained6.pda_copy_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s) (before : AspisX2.PhysicalAccountState)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (size : Aeneas.Std.Usize)
  (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_v1 (AspisRefine.Pool.Logged28.logged solana) (r, initial) payer target
        system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
'AspisRefine.State.RawRetained6.pda_frame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
'AspisRefine.State.RawRetained6.pda_copy_frame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawRetained6
noncomputable section
namespace AspisRefine.State.RawRetained6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawPdaCopy5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem pda_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (h : processor.create_or_allocate_pda_v1 (logged solana) (r,initial)
      payer payerOwner target system size pool seeds = .ok (.Ok (),(a,out))) :
    ∀ key, key ≠ payer.key → key ≠ target.key →
    fold u s v w before (out.map Entry.pool) key =
      fold u s v w before (initial.map Entry.pool) key := by
  intro key np nt
  have nc (ix : solana_instruction.Instruction) (amount space : U64)
      (built : solana_system_interface.instruction.create_account payer.key target.key amount space pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (builders.1 _ _ _ _ _ _ built key hw).elim np nt
  have na (ix : solana_instruction.Instruction) (space : U64)
      (built : solana_system_interface.instruction.allocate target.key space = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.1 _ _ _ built key hw)
  have ns (ix : solana_instruction.Instruction)
      (built : solana_system_interface.instruction.assign target.key pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.2 _ _ _ built key hw)
  have nf (ix : solana_instruction.Instruction) (amount : U64)
      (built : solana_system_interface.instruction.transfer payer.key target.key amount = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (transfer _ _ _ _ built key hw).elim np nt
  unfold processor.create_or_allocate_pda_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      unit_successes6
      repeat' first
      | rw [sr _ _ _ _ (raw_invoke_signed6 _ _ _ _ _ _ (by assumption)) key
          (by first | exact nc _ _ _ (by assumption) | exact ns _ (by assumption) | exact na _ _ (by assumption))]
      | rw [ur _ _ _ (raw_invoke6 _ _ _ _ _ (by assumption)) key
          (nf _ _ (by assumption))]

theorem pda_copy_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_v1 (logged solana) (r,initial)
      payer target system size pool seeds = .ok (.Ok copy,(a,out))) :
    ∀ key, key ≠ payer.key → key ≠ target.key →
    fold u s v w before (out.map Entry.pool) key =
      fold u s v w before (initial.map Entry.pool) key := by
  intro key np nt
  have nc (ix : solana_instruction.Instruction) (amount space : U64)
      (built : solana_system_interface.instruction.create_account payer.key target.key amount space pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (builders.1 _ _ _ _ _ _ built key hw).elim np nt
  have na (ix : solana_instruction.Instruction) (space : U64)
      (built : solana_system_interface.instruction.allocate target.key space = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.1 _ _ _ built key hw)
  have ns (ix : solana_instruction.Instruction)
      (built : solana_system_interface.instruction.assign target.key pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.2 _ _ _ built key hw)
  have nf (ix : solana_instruction.Instruction) (amount : U64)
      (built : solana_system_interface.instruction.transfer payer.key target.key amount = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (transfer _ _ _ _ built key hw).elim np nt
  unfold processor.create_or_allocate_pda_copy_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      unit_successes6
      repeat' first
      | rw [cr _ _ _ _ _ _ (by rw [← boundary]; exact raw_invoke_signed_copy_v16 _ _ _ _ _ _ _ (by assumption)) key
          (by first | exact nc _ _ _ (by assumption) | exact ns _ (by assumption))]
      | rw [sr _ _ _ _ (raw_invoke_signed6 _ _ _ _ _ _ (by assumption)) key
          (na _ _ (by assumption))]
      | rw [ur _ _ _ (raw_invoke6 _ _ _ _ _ (by assumption)) key
          (nf _ _ (by assumption))]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @pda_frame6
#check @pda_copy_frame6
#print axioms pda_frame6
#print axioms pda_copy_frame6
end AspisRefine.State.RawRetained6
end
```

### AspisStateRawInitialize6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawInitialize6.lean`, SHA256 `c315c20342fec2a191d3940505b9095cf3f292c120c9377a84157f2d33413556`, attempt `STATE-RAW-r6-AspisStateRawInitialize6-1794994547064584000`.

Declarations: `lane_retained6` :19.

Compiled output / axiom audit:

```text
AspisRefine.State.RawInitialize6.lane_retained6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (plan : AspisX2.pair_forest.InitializePlanV1) (lane : Aeneas.Std.Usize) (bound : ↑lane < 8)
  (payerIn payerOut : Option solana_pubkey.Pubkey) (created : Option AspisX2.account_write.AccountCopyV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisX2.pair_forest.create_initialize_lane_if_needed_v1 (AspisRefine.Pool.Logged28.logged solana) pool accounts plan
        lane payerIn (r, initial) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (payerOut, created), a, out)),
  (∀ (slot : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize slot = Aeneas.Std.Result.ok account →
        ↑slot ≠ 12 →
          ↑slot ≠ ↑lane + 1 →
            AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out)
                account.key =
              AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial)
                account.key) ∧
    (∀ (account : AspisX2.solana_account_info.AccountInfo),
        accounts.index_usize (Aeneas.Std.Usize.wrapping_add 1#usize lane) = Aeneas.Std.Result.ok account →
          ∀ (copy : AspisX2.account_write.AccountCopyV1),
            created = Option.some copy →
              AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out)
                  account.key =
                copy) ∧
      (created = Option.none → out = initial)
'AspisRefine.State.RawInitialize6.lane_retained6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawFrames6
noncomputable section
namespace AspisRefine.State.RawInitialize6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawRetained6
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_lane_copy6" : tactic => withMainContext do
  let target ← getMainTarget
  let found := target.find? fun e => e.isAppOf ``Option.some && e.getAppArgs[0]!.isConstOf ``account_write.AccountCopyV1
  let found ← match found with | some e => pure e | none => throwError "no retained copy"
  let value ← Term.exprToSyntax found.getAppArgs.back!
  let copyName := mkIdent `copied
  evalTactic (← `(tactic| (let $copyName:ident := $value)))

theorem lane_retained6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (plan : pair_forest.InitializePlanV1) (lane : Usize) (bound : lane.val < 8)
    (payerIn payerOut : Option solana_pubkey.Pubkey) (created : Option account_write.AccountCopyV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerIn
      (r,initial) = .ok (.Ok (payerOut,created),(a,out))) :
    (∀ slot account, Slice.index_usize accounts slot = .ok account → slot.val ≠ 12 →
      slot.val ≠ lane.val + 1 →
      fold u s v w before (out.map Entry.pool) account.key = fold u s v w before (initial.map Entry.pool) account.key) ∧
    (∀ account, Slice.index_usize accounts (Usize.wrapping_add 1#usize lane) = .ok account →
      ∀ copy, created = some copy → fold u s v w before (out.map Entry.pool) account.key = copy) ∧
    (created = none → out = initial) := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  trace_steps h
  all_goals try casesm* _ × _
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    simp only [pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX,pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at *
    first
    | solve | simp
    | name_lane_copy6
      have calls : ∃ payer target system size seeds owner ownerOut answer,
          Slice.index_usize accounts 12#usize = .ok payer ∧
          Slice.index_usize accounts (Usize.wrapping_add 1#usize lane) = .ok target ∧
          processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) (r,initial)
            payer owner target system size pool seeds = .ok (answer,(a,out)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue (ownerOut,copied)) := by
        exact ⟨_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption⟩
      obtain ⟨payer,target,system,size,seeds,owner,ownerOut,answer,hp,ht,hc,hbranch⟩ := calls
      rw [continued6 answer (ownerOut,copied) hbranch] at hc
      have indexVal : (Usize.wrapping_add 1#usize lane).val = lane.val + 1 := by
        rw [small_add 1#usize lane (by simp; omega)]
        simp only [UScalar.ofNatCore_val_eq]; omega
      refine ⟨?_,?_,?_⟩
      · intro slot account ha np nt
        apply owner_copy_frame6 clone builders transfer u s v w ur sr cr before r a initial out
          payer target system owner size pool seeds ownerOut copied hc account.key
        · exact unique_accounts_disjoint eqRow accounts unique slot 12#usize account payer
            (fun eq => np (by have := congrArg UScalar.val eq; simpa using this)) ha hp
        · exact unique_accounts_disjoint eqRow accounts unique slot (Usize.wrapping_add 1#usize lane) account target
            (fun eq => nt (by have := congrArg UScalar.val eq; simpa only [indexVal] using this)) ha ht
      · intro account ha other ho
        have same := Result.ok_injective (ht.symm.trans ha)
        cases same
        have sameCopy := Option.some.inj ho
        cases sameCopy
        exact owner_copy_endpoint6 clone u s v w visible before r a initial out payer target system owner size pool seeds
          ownerOut copied hc
      · intro impossible
        cases impossible

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @lane_retained6
#print axioms lane_retained6
end AspisRefine.State.RawInitialize6
end
```

### AspisStateRawInitializeBounds6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawInitializeBounds6.lean`, SHA256 `632580cc179744cb64344161fd63a5984d6491936ef9c4ca0c5cc5388eabe427`, attempt `STATE-RAW-r6-AspisStateRawInitializeBounds6-1794995608269576000`.

Declarations: `initialize_computed_bounds6` :32.

Compiled output / axiom audit:

```text
AspisRefine.State.RawInitialize6.initialize_computed_bounds6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.State.Log5.initializeTrace solana pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), a), out)),
  AspisRefine.State.Fold9.AllWriteBounds9 u s v w before out
'AspisRefine.State.RawInitialize6.initialize_computed_bounds6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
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
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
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
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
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
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawInitializeJoin6
import AspisStateRawWriteStage5
noncomputable section
namespace AspisRefine.State.RawInitialize6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5 AspisRefine.State.RawWriteStage5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_initialize_stage6" : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``initializeWrites do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    let answer ← whnf (← mkAppM ``Prod.fst #[returned])
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    for (n,e) in #[(`created6,args[2]!),(`masterImage6,args[3]!),(`laneImages6,args[4]!),(`initial6,args[5]!),
        (`final6,← mkAppM ``Prod.snd #[returned])] do
      let name6 := mkIdent n
      let value ← Term.exprToSyntax e
      evalTactic (← `(tactic| (let $name6 := $value)))
    return
  throwError "missing actual initialize WRITE stage"

theorem initialize_computed_bounds6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : initializeTrace solana pool accounts data rent r [] = .ok ((.Ok (),a),out)) :
    AllWriteBounds9 u s v w before out := by
  unfold initializeTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    name_initialize_stage6
    have unique : processor.require_unique_accounts accounts = .ok (.Ok ()) := by assumption
    unfold create_initialize_accounts_v1Trace at *
    obtain ⟨pre,creation,preEq⟩ := collect_inv _ Entry.pool [] initial6 _ _ (by assumption)
    have retained := initialize_retained_copies6 eqRow clone builders metas transfer u s v w ur sr cr unsignedCopy
      visible before pool accounts unique _ created6 r _ pre creation
    have lengths : ∀ slot index account len, slot.val < 9 →
        pair_forest.initialize_created_account_index_v1 slot = .ok index →
        Slice.index_usize accounts index = .ok account →
        pair_forest.initialize_data_len_v1 accounts created6 slot = .ok (.Ok len) →
        len.val = (fold u s v w before initial6 account.key).copied_data.deref.val.length := by
      intro slot index account len bound idx input read
      have indexEq : index = slot := Result.ok_injective (idx.symm.trans (initialize_index slot bound))
      subst index
      unfold pair_forest.initialize_data_len_v1 at read
      obtain ⟨copied,hcopied,read⟩ := bind_ok_inv _ _ _ read
      have copyState := retained slot account copied bound input hcopied
      rw [preEq]
      simp only [List.nil_append]
      cases copied with
      | none =>
        simp only [bind_ok,idx,input] at read
        rw [copyState]
        exact account_data_length before borrow account len read
      | some copy =>
        have eq := core.result.Result.Ok.inj (Result.ok_injective read)
        cases eq
        rw [copyState]
        simp only [alloc.vec.Vec.len,alloc.vec.Vec.deref,Usize.ofNatCore_val_eq,Slice.from_val]
    obtain ⟨suffix,output,_,checked⟩ := initialize_stage5 u s v w writeBoundary before accounts created6 masterImage6
      laneImages6 initial6 final6 lengths (by assumption)
    change AllWriteBounds9 u s v w before final6
    rw [output]
    apply checked_suffix_bounds9 u s v w before initial6 suffix _ checked
    rw [preEq]
    simp [List.all_map,Entry.isWrite]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_computed_bounds6
#print axioms initialize_computed_bounds6
end AspisRefine.State.RawInitialize6
end
```

### AspisStateRawInitializeJoin6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawInitializeJoin6.lean`, SHA256 `86351d931bc47e14a4948d7e51bf2a905287ebb42a1702681a90c1d9c365ffe6`, attempt `STATE-RAW-r6-AspisStateRawInitializeJoin6-1794995592317051000`.

Declarations: `initialize_retained_copies6` :72.

Compiled output / axiom audit:

```text
AspisRefine.State.RawInitialize6.initialize_retained_copies6 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
  (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
  (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s) (before : AspisX2.PhysicalAccountState)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (unique :
    AspisX2.processor.require_unique_accounts accounts = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (plan : AspisX2.pair_forest.InitializePlanV1) (created : AspisX2.pair_forest.InitializeCreatedV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisX2.pair_forest.create_initialize_accounts_v1 (AspisRefine.Pool.Logged28.logged solana) pool accounts plan
        (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok created, a, calls))
  (slot : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo)
  (copied : Option AspisX2.account_write.AccountCopyV1),
  ↑slot < 9 →
    accounts.index_usize slot = Aeneas.Std.Result.ok account →
      created.created.index_usize slot = Aeneas.Std.Result.ok copied →
        match copied with
        | Option.none =>
          AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              account.key =
            before account.key
        | Option.some copy =>
          AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              account.key =
            copy
'AspisRefine.State.RawInitialize6.initialize_retained_copies6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawInitialize6
import AspisStateRawVaultFrame6
noncomputable section
namespace AspisRefine.State.RawInitialize6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawRetained6
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "initialize_facts6" : tactic => withMainContext do
  let localExpr (n : Name) := Term.elabTerm (mkIdent n) none
  let locals (ns : List Name) := ns.toArray.mapM localExpr
  let fst (e : Expr) := do whnf (← mkAppM ``Prod.fst #[e])
  let snd (e : Expr) := do whnf (← mkAppM ``Prod.snd #[e])
  let add (n : String) (proof : Expr) : TacticM Unit := do
    let proofName := mkIdent (Name.mkSimple n)
    let proofSyntax ← Term.exprToSyntax proof
    evalTactic (← `(tactic| (have $proofName:ident := $proofSyntax)))
  let ctx ← getLCtx
  for d in ctx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    unless lhs.isAppOf ``pair_forest.create_initialize_lane_if_needed_v1 ||
      lhs.isAppOf ``processor.initialize_vault_account ||
      lhs.isAppOf ``processor.create_or_allocate_pda_copy_owner_and_account_v1 do continue
    let args := lhs.getAppArgs
    let returned := rhs.getAppArgs.back!
    let answer ← fst returned
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let value := answer.getAppArgs.back!
    let after ← snd returned
    if lhs.isAppOf ``pair_forest.create_initialize_lane_if_needed_v1 then
      let numeral ← whnf (← mkAppM ``UScalar.val #[args[5]!])
      let n := numeral.natLit!
      let preArgs ← locals [`eqRow,`clone,`builders,`transfer,`u,`s,`v,`w,`ur,`sr,`cr,`visible,`before,`pool,`accounts,`unique]
      let partialApp ← mkAppM ``lane_retained6 (preArgs ++ #[args[4]!,args[5]!])
      let type ← whnf (← inferType partialApp)
      let bound ← Term.elabTerm (← `(by decide)) (some type.bindingDomain!)
      let proof ← mkAppM ``lane_retained6 (preArgs ++ #[args[4]!,args[5]!,bound,args[6]!,← fst value,← snd value,
        ← fst args[7]!,← fst after,← snd args[7]!,← snd after,mkFVar d.fvarId])
      add s!"laneFacts{n}" proof
      let copyName := mkIdent (Name.mkSimple s!"laneCopy{n}")
      let copy ← Term.exprToSyntax (← snd value)
      evalTactic (← `(tactic| let $copyName := $copy))
    if lhs.isAppOf ``processor.initialize_vault_account then
      let preArgs ← locals [`clone,`builders,`metas,`transfer,`u,`s,`v,`w,`ur,`sr,`unsignedCopy,`before]
      add "vaultFacts6" (← mkAppM ``vault_frame6 (preArgs ++ #[← fst args[2]!,← fst after,← snd args[2]!,← snd after] ++ #[args[3]!,args[4]!,args[5]!,args[6]!,args[7]!,args[8]!,args[10]!,args[9]!,args[11]!,mkFVar d.fvarId]))
    if lhs.isAppOf ``processor.create_or_allocate_pda_copy_owner_and_account_v1 then
      let tail := #[← fst args[2]!,← fst after,← snd args[2]!,← snd after,args[3]!,args[5]!,args[6]!,args[4]!,args[7]!,args[8]!,args[9]!,← fst value,← snd value,mkFVar d.fvarId]
      let targetName := mkIdent `masterTarget6
      let target ← Term.exprToSyntax args[5]!
      evalTactic (← `(tactic| let $targetName := $target))
      let valueName := mkIdent `masterValue6
      let copied ← Term.exprToSyntax (← snd value)
      evalTactic (← `(tactic| let $valueName := $copied))
      add "masterCopy6" (← mkAppM ``owner_copy_endpoint6 ((← locals [`clone,`u,`s,`v,`w,`visible,`before]) ++ tail))
      add "masterFrame6" (← mkAppM ``owner_copy_frame6 ((← locals [`clone,`builders,`transfer,`u,`s,`v,`w,`ur,`sr,`cr,`before]) ++ tail))

macro "take_initialize_lane6 " h:ident : tactic => `(tactic| (
  obtain ⟨⟨answer6,rt6⟩,call6,$h⟩ := bind_ok_inv _ _ _ $h
  dsimp only [Aeneas.Std.uncurry] at *
  rcases answer6 with value6 | err6
  all_goals first
  | (have bad6 := congrArg Prod.fst (Result.ok_injective $h); cases bad6)
  | (rcases value6 with ⟨owner6,copy6⟩; simp only [bind_ok] at *)))

theorem initialize_retained_copies6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (plan : pair_forest.InitializePlanV1) (created : pair_forest.InitializeCreatedV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.create_initialize_accounts_v1 (logged solana) pool accounts plan (r,[]) =
      .ok (.Ok created,(a,calls))) :
    ∀ slot account copied, slot.val < 9 → Slice.index_usize accounts slot = .ok account →
      Array.index_usize created.created slot = .ok copied →
      match copied with
      | none => fold u s v w before (calls.map Entry.pool) account.key = before account.key
      | some copy => fold u s v w before (calls.map Entry.pool) account.key = copy := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  obtain ⟨ma,hma,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨mint,hmint,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨vault,hvault,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨token,htoken,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨payer,hpayer,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨system,hsystem,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨createMaster,hcreate,h⟩ := bind_ok_inv _ _ _ h
  cases createMaster with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    obtain ⟨payerOwner,howner,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨result,rt⟩,vaultCreation,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases result with
    | Err e =>
      have bad := congrArg Prod.fst (Result.ok_injective h)
      cases bad
    | Ok done =>
      cases done
      have he := Result.ok_injective h
      cases he
      simp only [Aeneas.Std.lift] at *
      simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX,
        pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] at *
      initialize_facts6
      intro slot account copied bound input indexed
      have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
        slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
      rcases casesSlot with hs | hs | hs | hs | hs | hs | hs | hs | hs
      · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 0#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 0#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts2).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts1).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts0).1 0#usize account input (by decide) (by decide)]
        rfl
      · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 1#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 1#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts2).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts1).1 1#usize account input (by decide) (by decide)]
        change match laneCopy0 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy0 with
        | none =>
          rw [(laneFacts0).2.2 hc]
          rfl
        | some copy =>
          apply (laneFacts0).2.1 account _ copy hc
          have indexEq := initialize_lane_index 0#usize 1#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 2#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 2#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts2).1 2#usize account input (by decide) (by decide)]
        change match laneCopy1 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy1 with
        | none =>
          rw [(laneFacts1).2.2 hc]
          rw [(laneFacts0).1 2#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts1).2.1 account _ copy hc
          have indexEq := initialize_lane_index 1#usize 2#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 3#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 3#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 3#usize account input (by decide) (by decide)]
        change match laneCopy2 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy2 with
        | none =>
          rw [(laneFacts2).2.2 hc]
          rw [(laneFacts1).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 3#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts2).2.1 account _ copy hc
          have indexEq := initialize_lane_index 2#usize 3#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 4#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 4#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 4#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 4#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 4#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 4#usize account input (by decide) (by decide)]
        change match laneCopy3 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy3 with
        | none =>
          rw [(laneFacts3).2.2 hc]
          rw [(laneFacts2).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 4#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts3).2.1 account _ copy hc
          have indexEq := initialize_lane_index 3#usize 4#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 5#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 5#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 5#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 5#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 5#usize account input (by decide) (by decide)]
        change match laneCopy4 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy4 with
        | none =>
          rw [(laneFacts4).2.2 hc]
          rw [(laneFacts3).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 5#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts4).2.1 account _ copy hc
          have indexEq := initialize_lane_index 4#usize 5#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 6#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 6#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 6#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 6#usize account input (by decide) (by decide)]
        change match laneCopy5 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy5 with
        | none =>
          rw [(laneFacts5).2.2 hc]
          rw [(laneFacts4).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 6#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts5).2.1 account _ copy hc
          have indexEq := initialize_lane_index 5#usize 6#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 7#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 7#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 7#usize account input (by decide) (by decide)]
        change match laneCopy6 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy6 with
        | none =>
          rw [(laneFacts6).2.2 hc]
          rw [(laneFacts5).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 7#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts6).2.1 account _ copy hc
          have indexEq := initialize_lane_index 6#usize 7#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 8#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 8#usize 10#usize account _ (by decide) input (by assumption))]
        change match laneCopy7 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy7 with
        | none =>
          rw [(laneFacts7).2.2 hc]
          rw [(laneFacts6).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 8#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts7).2.1 account _ copy hc
          have indexEq := initialize_lane_index 7#usize 8#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
  | true =>
    simp only [ite_true,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨mintBytes,hbytes,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨payerOwner,howner,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨made,rt⟩,masterCreation,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_eq] at h
      have bad := congrArg Prod.fst (Result.ok_injective h)
      cases bad
    | Ok value =>
      rcases value with ⟨owner,copy⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      obtain ⟨payerOwner,howner,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨⟨result,rt⟩,vaultCreation,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases result with
      | Err e =>
        have bad := congrArg Prod.fst (Result.ok_injective h)
        cases bad
      | Ok done =>
        cases done
        have he := Result.ok_injective h
        cases he
        simp only [Aeneas.Std.lift] at *
        simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX,
          pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] at *
        initialize_facts6
        intro slot account copied bound input indexed
        have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
          slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
        rcases casesSlot with hs | hs | hs | hs | hs | hs | hs | hs | hs
        · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 0#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 0#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 0#usize account input (by decide) (by decide)]
          change fold u s v w before _ account.key = masterValue6
          have same : masterTarget6 = account := Result.ok_injective
            ((show Slice.index_usize accounts 0#usize = .ok masterTarget6 from by assumption).symm.trans input)
          rw [← same]
          exact masterCopy6
        · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 1#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 1#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 1#usize account input (by decide) (by decide)]
          change match laneCopy0 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy0 with
          | none =>
            rw [(laneFacts0).2.2 hc]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 1#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 1#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts0).2.1 account _ copy hc
            have indexEq := initialize_lane_index 0#usize 1#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 2#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 2#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 2#usize account input (by decide) (by decide)]
          change match laneCopy1 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy1 with
          | none =>
            rw [(laneFacts1).2.2 hc]
            rw [(laneFacts0).1 2#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 2#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 2#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts1).2.1 account _ copy hc
            have indexEq := initialize_lane_index 1#usize 2#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 3#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 3#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 3#usize account input (by decide) (by decide)]
          change match laneCopy2 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy2 with
          | none =>
            rw [(laneFacts2).2.2 hc]
            rw [(laneFacts1).1 3#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 3#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 3#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 3#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts2).2.1 account _ copy hc
            have indexEq := initialize_lane_index 2#usize 3#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 4#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 4#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 4#usize account input (by decide) (by decide)]
          change match laneCopy3 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy3 with
          | none =>
            rw [(laneFacts3).2.2 hc]
            rw [(laneFacts2).1 4#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 4#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 4#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 4#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 4#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts3).2.1 account _ copy hc
            have indexEq := initialize_lane_index 3#usize 4#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 5#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 5#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 5#usize account input (by decide) (by decide)]
          change match laneCopy4 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy4 with
          | none =>
            rw [(laneFacts4).2.2 hc]
            rw [(laneFacts3).1 5#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 5#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 5#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 5#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 5#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 5#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts4).2.1 account _ copy hc
            have indexEq := initialize_lane_index 4#usize 5#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 6#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 6#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 6#usize account input (by decide) (by decide)]
          change match laneCopy5 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy5 with
          | none =>
            rw [(laneFacts5).2.2 hc]
            rw [(laneFacts4).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts3).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 6#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 6#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 6#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts5).2.1 account _ copy hc
            have indexEq := initialize_lane_index 5#usize 6#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 7#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 7#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 7#usize account input (by decide) (by decide)]
          change match laneCopy6 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy6 with
          | none =>
            rw [(laneFacts6).2.2 hc]
            rw [(laneFacts5).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts4).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts3).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 7#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 7#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 7#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts6).2.1 account _ copy hc
            have indexEq := initialize_lane_index 6#usize 7#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 8#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 8#usize 10#usize account _ (by decide) input (by assumption))]
          change match laneCopy7 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy7 with
          | none =>
            rw [(laneFacts7).2.2 hc]
            rw [(laneFacts6).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts5).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts4).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts3).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 8#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 8#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 8#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts7).2.1 account _ copy hc
            have indexEq := initialize_lane_index 7#usize 8#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_retained_copies6
#print axioms initialize_retained_copies6
end AspisRefine.State.RawInitialize6
end
```

### AspisStateRawRetained6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawRetained6.lean`, SHA256 `942ed58ae5d713a03afe607ee273c941a5fd937f916f184fd65cea73d97aa187`, attempt `STATE-RAW-r6-AspisStateRawRetained6-1794996412592494000`.

Declarations: `owner_copy_endpoint6` :15, `raw_invoke6` :58, `raw_invoke_signed6` :68, `raw_invoke_copy_v16` :78, `raw_invoke_copy_two_v16` :88, `raw_invoke_signed_copy_v16` :98, `raw_invoke_signed_copy_owner_and_account_v16` :108, `continued6` :118, `owner_copy_frame6` :134.

Compiled output / axiom audit:

```text
'AspisRefine.State.RawRetained6.raw_invoke6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke]
'AspisRefine.State.RawRetained6.raw_invoke_signed6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke_signed]
'AspisRefine.State.RawRetained6.raw_invoke_copy_v16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawRetained6.raw_invoke_copy_two_v16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawRetained6.raw_invoke_signed_copy_v16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawRetained6.raw_invoke_signed_copy_owner_and_account_v16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawRetained6.continued6' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.State.RawRetained6.owner_copy_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s) (before : AspisX2.PhysicalAccountState)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (size : Aeneas.Std.Usize) (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_owner_and_account_v1 (AspisRefine.Pool.Logged28.logged solana)
        (r, initial) payer payerOwner target system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (owner, copy), a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
'AspisRefine.State.RawRetained6.owner_copy_frame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
AspisRefine.State.RawRetained6.owner_copy_endpoint6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
  (before : AspisX2.PhysicalAccountState) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (size : Aeneas.Std.Usize) (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_owner_and_account_v1 (AspisRefine.Pool.Logged28.logged solana)
        (r, initial) payer payerOwner target system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (owner, copy), a, out)),
  AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) target.key =
    copy
'AspisRefine.State.RawRetained6.owner_copy_endpoint6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source, including every hypothesis and proof:

```lean
import RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6
import RuntimeCpi_S2TrustedSdkBorrow_unsignedCopyFrame6
import SdkInstructionBuilders_unseededWritable6
import AspisStateRawCheckpoint5
import AspisStateInitializeLog11

/-! Retained source copies on the ordered complete-trace endpoint fold. -/
noncomputable section
namespace AspisRefine.State.RawRetained6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawPdaCopy5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem owner_copy_endpoint6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (owner : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) (r,initial)
      payer payerOwner target system size pool seeds = .ok (.Ok (owner,copy),(a,out))) :
    fold u s v w before (out.map Entry.pool) target.key = copy := by
  have raw (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds oi ci owner copy)
      (call : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1
        r ix infos seeds oi ci = .ok (.Ok (owner,copy),a)) :
      account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci = .ok (.Ok (owner,copy)) := by
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 at call
    obtain ⟨answer,hr,he⟩ := bind_ok_inv _ _ _ call
    have eq := congrArg Prod.fst (Result.ok_injective he)
    simp only at eq
    rwa [eq] at hr
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      change s _ _ _ _ _ = copy
      apply visible _ _ _ 0#usize 1#usize owner copy _ _
      · apply raw; assumption
      · simp [Array.to_slice,Array.make,Slice.index_usize]

theorem raw_invoke6 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos)
    (answer : core.result.Result (Unit) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke r ix infos = .ok (answer,a)) :
    solana_program.program.invoke ix infos = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_signed6 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds)
    (answer : core.result.Result (Unit) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed r ix infos seeds = .ok (answer,a)) :
    solana_program.program.invoke_signed ix infos seeds = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_copy_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos ci)
    (answer : core.result.Result (account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1 r ix infos ci = .ok (answer,a)) :
    account_write.invoke_copy_v1 ix infos ci = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_copy_two_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos ci di)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 r ix infos ci di = .ok (answer,a)) :
    account_write.invoke_copy_two_v1 ix infos ci di = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_signed_copy_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds ci)
    (answer : core.result.Result (account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos seeds ci = .ok (answer,a)) :
    account_write.invoke_signed_copy_v1 ix infos seeds ci = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_signed_copy_owner_and_account_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds oi ci)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 r ix infos seeds oi ci = .ok (answer,a)) :
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem continued6 {A : Type} (answer : core.result.Result A solana_program_error.ProgramError) (value : A)
    (h : core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue value)) :
    answer = .Ok value := by
  cases answer <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

open Lean Meta Elab Tactic in
elab "unit_successes6" : tactic => withMainContext do
  let ctx ← getLCtx
  for d in ctx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      if ← isDefEq ty (← Term.elabType (← `(core.result.Result Unit solana_program_error.ProgramError))) then
        let term ← Term.exprToSyntax (mkFVar d.fvarId)
        evalTactic (← `(tactic| try have success6 : $term = .Ok () := continued6 _ _ (by assumption)))
  evalTactic (← `(tactic| subst_vars))

theorem owner_copy_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (owner : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) (r,initial)
      payer payerOwner target system size pool seeds = .ok (.Ok (owner,copy),(a,out))) :
    ∀ key, key ≠ payer.key → key ≠ target.key →
    fold u s v w before (out.map Entry.pool) key =
      fold u s v w before (initial.map Entry.pool) key := by
  intro key np nt
  have nc (ix : solana_instruction.Instruction) (amount space : U64)
      (built : solana_system_interface.instruction.create_account payer.key target.key amount space pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (builders.1 _ _ _ _ _ _ built key hw).elim np nt
  have na (ix : solana_instruction.Instruction) (space : U64)
      (built : solana_system_interface.instruction.allocate target.key space = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.1 _ _ _ built key hw)
  have ns (ix : solana_instruction.Instruction)
      (built : solana_system_interface.instruction.assign target.key pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.2 _ _ _ built key hw)
  have nf (ix : solana_instruction.Instruction) (amount : U64)
      (built : solana_system_interface.instruction.transfer payer.key target.key amount = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (transfer _ _ _ _ built key hw).elim np nt
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      unit_successes6
      repeat' first
      | rw [cr _ _ _ _ _ _ _ _ (raw_invoke_signed_copy_owner_and_account_v16 _ _ _ _ _ _ _ _ (by assumption)) key
          (by first | exact nc _ _ _ (by assumption) | exact ns _ (by assumption))]
      | rw [sr _ _ _ _ (raw_invoke_signed6 _ _ _ _ _ _ (by assumption)) key
          (na _ _ (by assumption))]
      | rw [ur _ _ _ (raw_invoke6 _ _ _ _ _ (by assumption)) key
          (nf _ _ (by assumption))]

set_option pp.fullNames true
set_option pp.piBinderNames true
#print axioms raw_invoke6
#print axioms raw_invoke_signed6
#print axioms raw_invoke_copy_v16
#print axioms raw_invoke_copy_two_v16
#print axioms raw_invoke_signed_copy_v16
#print axioms raw_invoke_signed_copy_owner_and_account_v16
#print axioms continued6
#check @owner_copy_frame6
#print axioms owner_copy_frame6
#check @owner_copy_endpoint6
#print axioms owner_copy_endpoint6
end AspisRefine.State.RawRetained6
end
```

### AspisStateRawVaultFrame6.lean

Source `docs/research/future-version/lean/refine/AspisStateRawVaultFrame6.lean`, SHA256 `e9acafe1b0bff5c38845687c9381fae6d193a581a7d5bf120381d05c4afd6d3f`, attempt `STATE-RAW-r6-AspisStateRawVaultFrame6-1794994587049530000`.

Declarations: `vault_frame6` :10.

Compiled output / axiom audit:

```text
AspisRefine.State.RawRetained6.vault_frame6 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (transfer : AspisContracts.SdkInstructionBuilders.transferWritable) (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u) (before : AspisX2.PhysicalAccountState)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (pool master : solana_pubkey.Pubkey) (mint target token payer system : AspisX2.solana_account_info.AccountInfo)
  (payerOwner : solana_pubkey.Pubkey) (prep : AspisX2.processor.VaultPreparationV1)
  (h :
    AspisX2.processor.initialize_vault_account (AspisRefine.Pool.Logged28.logged solana) (r, initial) pool master mint
        target token payer payerOwner system prep =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), a, out))
  (key : solana_pubkey.Pubkey),
  key ≠ payer.key →
    key ≠ target.key →
      AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) key =
        AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool initial) key
'AspisRefine.State.RawRetained6.vault_frame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawFrames6
import AspisStateInitializeToken11
noncomputable section
namespace AspisRefine.State.RawRetained6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawPdaCopy5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem vault_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (pool master : solana_pubkey.Pubkey) (mint target token payer system : solana_account_info.AccountInfo)
    (payerOwner : solana_pubkey.Pubkey) (prep : processor.VaultPreparationV1)
    (h : processor.initialize_vault_account (logged solana) (r,initial) pool master mint target token
      payer payerOwner system prep = .ok (.Ok (),(a,out))) :
    ∀ key, key ≠ payer.key → key ≠ target.key →
      fold u s v w before (out.map Entry.pool) key = fold u s v w before (initial.map Entry.pool) key := by
  intro key np nt
  unfold processor.initialize_vault_account at h
  obtain ⟨empty,he,h⟩ := bind_ok_inv _ _ _ h
  cases empty with
  | true =>
    simp only [ite_true] at h
    have eq := Result.ok_injective h
    cases eq
    rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    simp only [metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨address,ha,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨poolBytes,hp,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨tokenId,ht,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨made,rt1⟩,hc,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_eq] at h
    | Ok done =>
      cases done
      have first := pda_frame6 clone builders transfer u s v w ur sr before r rt1.1 initial rt1.2
        payer target system payerOwner _ _ _ hc key np nt
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨authority,hau,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨data1,hd1,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨authorityBytes,hab,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨data2,hd2,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨⟨ai,b1⟩,hi,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨⟨mi,b2⟩,hm,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨⟨ti,b3⟩,hti,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases clone target ai b1 hi
      cases clone mint mi b2 hm
      cases clone token ti b3 hti
      obtain ⟨⟨answer,rt2⟩,call,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases answer with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_eq] at h
      | Ok copy =>
        simp only [bind_ok] at h
        obtain ⟨checked,check,h⟩ := bind_ok_inv _ _ _ h
        have runtimeEq := congrArg Prod.snd (Result.ok_injective h)
        dsimp only at runtimeEq
        have logEq := congrArg Prod.snd runtimeEq
        dsimp only at logEq
        rw [← logEq]
        dsimp only [logged] at call
        obtain ⟨raw,log⟩ := appendCall_inv rt1.1 rt2.1 rt1.2 rt2.2 _ _ _ call
        rw [log]
        simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
        rw [cr.1 _ _ _ _ _ (raw_invoke_copy_v16 _ _ _ _ _ _ raw) key ?_]
        · exact first
        · intro hw
          apply nt
          have same : target.key = key := by
            simpa [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make] using hw
          exact same.symm

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @vault_frame6
#print axioms vault_frame6
end AspisRefine.State.RawRetained6
end
```

### RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6.lean

Source `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6.lean`, SHA256 `03898759efec2fa3cd671b859abdb010f326e04d84cbc5c3092fd83dd163e9e4`, attempt `STATE-RAW-r6-RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6-1794996297099824000`.

Declarations: `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6` :11, `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6` :19.

Compiled output / axiom audit:

```text
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawPdaCopy5

/-! RuntimeCpi + S2TrustedSdkBorrow, owner-and-account read-back wrapper.
This is the same adopted refreshed-field boundary as form 4, applied to the
owner-and-account wrapper in the pinned Pool trust map. The owner index and
copy index remain distinct. No creation, retained-copy or WRITE fact is a row.
Unseeded SDK builder footprints are in SdkInstructionBuilders_unseededWritable6. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6
    (post : SignedInvocationPostState) : Prop :=
  ∀ ix infos seeds oi ci owner copy account before,
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci =
      .ok (.Ok (owner,copy)) →
    Slice.index_usize infos ci = .ok account →
    post ix infos seeds before account.key = copy

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6
    (post : SignedInvocationPostState) : Prop :=
  ∀ ix infos seeds oi ci owner copy before,
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci =
      .ok (.Ok (owner,copy)) →
    ∀ key, ¬ instructionWritable ix key → post ix infos seeds before key = before key

end AspisX2
```

### RuntimeCpi_S2TrustedSdkBorrow_unsignedCopyFrame6.lean

Source `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_unsignedCopyFrame6.lean`, SHA256 `96906da12c29aec5aa8768b978e73cd6395408476751d9a5be5e959b0a0867f1`, attempt `STATE-RAW-r6-RuntimeCpi_S2TrustedSdkBorrow_unsignedCopyFrame6-1794995778062440000`.

Declarations: `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6` :9.

Compiled output / axiom audit:

```text
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawPdaCopy5

/-! RuntimeCpi + S2TrustedSdkBorrow writable-set/read-back row, unsigned
copy wrappers (Pool trust-map items 60 and 61, read-back form 4). Only a primitive instruction
footprint is a contract; no source planner or retained-copy fact is included. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6
    (post : InvocationPostState) : Prop :=
  (∀ ix infos ci copy before,
    account_write.invoke_copy_v1 ix infos ci = .ok (.Ok copy) →
    ∀ key, ¬ instructionWritable ix key → post ix infos before key = before key) ∧
  (∀ ix infos ci di copy other before,
    account_write.invoke_copy_two_v1 ix infos ci di = .ok (.Ok (copy,other)) →
    ∀ key, ¬ instructionWritable ix key → post ix infos before key = before key)

end AspisX2
```

### SdkInstructionBuilders_unseededWritable6.lean

Source `docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_unseededWritable6.lean`, SHA256 `e965acdeb0c46c12bb61de293b76feb2e0c1a78d43a284276d678767173720a2`, attempt `STATE-RAW-r6-SdkInstructionBuilders_unseededWritable6-1794995569440742000`.

Declarations: `AspisContracts.SdkInstructionBuilders.unseededWritable6` :9.

Compiled output / axiom audit:

```text
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawPdaCopy5

/-! SdkInstructionBuilders, unseeded System create/allocate/assign metas.
These forward writable-set footprints mirror the existing seeded builder
contracts. They specify SDK builder outputs, not an Aspis handler invariant. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.unseededWritable6 : Prop :=
  (∀ payer target amount space owner ix,
    solana_system_interface.instruction.create_account payer target amount space owner = .ok ix →
    ∀ key, instructionWritable ix key → key = payer ∨ key = target) ∧
  (∀ target space ix,
    solana_system_interface.instruction.allocate target space = .ok ix →
    ∀ key, instructionWritable ix key → key = target) ∧
  (∀ target owner ix,
    solana_system_interface.instruction.assign target owner = .ok ix →
    ∀ key, instructionWritable ix key → key = target)
end AspisX2
```
