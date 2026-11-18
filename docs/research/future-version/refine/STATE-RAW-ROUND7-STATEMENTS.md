# STATE-RAW round 7 — all full statements, contracts and proofs

All 22 elaborated theorem signatures, expanded target predicates, EntryOwner and AllWriteBounds9:

```text
AspisRefine.State.RawTargets7.fresh_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (owner : a.owner = (before a.key).copied_owner) (expected : solana_pubkey.Pubkey) (size : Aeneas.Std.Usize)
  (prep : AspisX2.processor.FreshPdaPreparationV1)
  (h :
    AspisX2.processor.plan_fresh_program_pda a pool expected size =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok prep)),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.zeroed_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (h :
    AspisX2.pair_forest.account_is_zeroed_program_page a pool =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok Bool.true)),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.page_size7 : AspisX2.aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES =
  Aeneas.Std.Result.ok 8256#usize
AspisRefine.State.RawTargets7.page_208_rejected7 : ∀ (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (pool : solana_pubkey.Pubkey) (n : Aeneas.Std.U64) (size : (↑bytes).length = 208)
  (header : AspisX2.history.RootPageHeaderV1)
  (h :
    AspisX2.history.validate_root_page_bytes bytes pool n =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok header)),
  False
AspisRefine.State.RawTargets7.validated_page_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (la a : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (writable : Bool)
  (bump : Option Aeneas.Std.U8) (header : AspisX2.history.RootPageHeaderV1)
  (h :
    AspisX2.pair_forest.validate_lane_current_page pool la a lane writable bump =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok header)),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.deposit_targets7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.depositTrace inst pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.initialize_targets7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.initializeTrace inst pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.checkpoint_targets7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.checkpointTrace inst pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.planned_marker_safe_seeded7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (owner : a.owner = (before a.key).copied_owner)
  (payload : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (h :
    AspisX2.nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool a payload =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok planned)),
  AspisRefine.State.RawTargets7.Safe7 pool before a ∧ AspisRefine.State.RawTargets7.Seeded7 pool a
@AspisRefine.State.RawTargets7.prepare_marker_safe_seeded7 : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R) (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtimeOut)),
  ∃ account,
    accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
      AspisRefine.State.RawTargets7.Safe7 pool before account ∧ AspisRefine.State.RawTargets7.Seeded7 pool account
AspisRefine.State.RawTargets7.initialize_lane_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool master : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (owner : a.owner = (before a.key).copied_owner) (id : Aeneas.Std.U8) (prep : AspisX2.processor.FreshPdaPreparationV1)
  (bump : Aeneas.Std.U8)
  (h :
    AspisX2.pair_forest.plan_initialize_lane_v1 pool master a id =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (prep, bump))),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.initialize_plan_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (plan : AspisX2.pair_forest.InitializePlanV1)
  (h :
    AspisX2.pair_forest.plan_initialize_accounts_v1 pool accounts =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (slot : Aeneas.Std.Usize),
  ↑slot < 9 →
    ∀ (a : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize slot = Aeneas.Std.Result.ok a → AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.read_range_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo) (len start stop : Aeneas.Std.Usize)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (read : AspisX2.pair_forest.account_data_len_v1 a = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len))
  (range : AspisRefine.Pool.VaultConfig.Write6.Checked len start stop bytes) (large : 208 < ↑stop),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.checkpoint_target_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (ma ca : AspisX2.solana_account_info.AccountInfo)
  (owner : ca.owner = (before ca.key).copied_owner) (lanes : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1)
  (h :
    AspisX2.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool ma lanes ca =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan)),
  AspisRefine.State.RawTargets7.Safe7 pool before ca
AspisRefine.State.RawTargets7.deposit_page_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (la current : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (sequence : Aeneas.Std.U64)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (tokenStart count : Aeneas.Std.Usize)
  (currentInput :
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = Aeneas.Std.Result.ok current)
  (h :
    AspisX2.pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (mode, tokenStart, count))),
  ∃ page,
    accounts.index_usize (AspisRefine.Pool.VaultConfig.Write6.selected_deposit_page mode) = Aeneas.Std.Result.ok page ∧
      AspisRefine.State.RawTargets7.Safe7 pool before page
AspisRefine.State.RawTargets7.terminal_page_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (withdrawal : Bool)
  (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (h :
    AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts lane withdrawal hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout)),
  ∃ page,
    accounts.index_usize (AspisRefine.Pool.VaultConfig.Write6.selected_terminal_page layout) =
        Aeneas.Std.Result.ok page ∧
      AspisRefine.State.RawTargets7.Safe7 pool before page
AspisRefine.State.RawTargets7.fitted_image_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) {n : Aeneas.Std.Usize} (a : AspisX2.solana_account_info.AccountInfo)
  (image : Aeneas.Std.Array Aeneas.Std.U8 n) (len start stop : Aeneas.Std.Usize)
  (read : AspisX2.pair_forest.account_data_len_v1 a = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len))
  (fit : AspisX2.pair_forest.write_range_fits_v1 len start stop image.to_slice.len = Aeneas.Std.Result.ok Bool.true)
  (large : 208 < ↑n), AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.deposit_lane_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) {R : Type} (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (writable : Aeneas.Std.Usize) (created : Option Aeneas.Std.Usize)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (inputs : AspisX2.pair_forest.DepositInputsV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.depositWrites accounts writable created mode inputs initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ a,
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok a ∧
      AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.terminal_lane_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) {R : Type} (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.terminalWrites accounts layout lane verified image created initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ a, accounts.index_usize 2#usize = Aeneas.Std.Result.ok a ∧ AspisRefine.State.RawTargets7.Safe7 pool before a
@AspisRefine.State.RawTargets7.terminal_targets7 : ∀ {R : Type} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.run inst pool accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
@AspisRefine.State.RawTargets7.all_source_targets7 : ∀ {R : Type} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind)
  (log : List (AspisRefine.Pool.Combined30.Entry R))
  (source : AspisRefine.Pool.VaultConfig.Write6.SourceLog inst pool accounts kind log)
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ log →
    AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.f4_same_frame7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
  (system : solana_pubkey.Pubkey) (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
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
            AspisRefine.State.Fold9.AllWriteBounds9 u s v w before log ∧
              ∀ (prior tail : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
                (account : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
                (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
                (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
                log = prior ++ AspisRefine.Pool.Combined30.Entry.WRITE account start stop bytes answer :: tail →
                  ∀ (marker : solana_pubkey.Pubkey),
                    AspisRefine.State.Fold8.ExistingMarker8 pool before marker →
                      account.key ≠ marker ∧
                        w account start stop bytes (AspisRefine.Pool.Faithful31.fold u s v w before prior) marker =
                            AspisRefine.Pool.Faithful31.fold u s v w before prior marker ∧
                          after =
                            AspisRefine.Pool.Faithful31.fold u s v w
                              (w account start stop bytes (AspisRefine.Pool.Faithful31.fold u s v w before prior)) tail
def AspisRefine.State.RawTargets7.Safe7 : (pool : solana_pubkey.Pubkey) →
  (before : AspisX2.PhysicalAccountState) → (a : AspisX2.solana_account_info.AccountInfo) → Prop :=
fun pool before a => ¬AspisRefine.State.Fold8.ExistingMarker8 pool before a.key
def AspisRefine.State.RawTargets7.Seeded7 : (pool : solana_pubkey.Pubkey) →
  (a : AspisX2.solana_account_info.AccountInfo) → Prop :=
fun pool a =>
  ∃ master encoding address seed text,
    AspisX2.nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (address, seed)) ∧
      Aeneas.Std.core.cmp.PartialEq.ne.trait_default AspisX2.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a.key
            address =
          Aeneas.Std.Result.ok Bool.false ∧
        AspisX2.solana_pubkey.Pubkey.create_with_seed master text pool =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok address)
def AspisRefine.State.Fold8.ExistingMarker8 : (program : solana_pubkey.Pubkey) →
  (state : AspisX2.PhysicalAccountState) → (key : solana_pubkey.Pubkey) → Prop :=
fun program state key =>
  AspisRefine.State.Occupied program state key ∧
    (↑(state key).copied_data.deref).length = 208 ∧
      ∃ payload,
        AspisX2.aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker (state key).copied_data.deref =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok payload)
def AspisRefine.State.Occupied : (program : solana_pubkey.Pubkey) →
  (state : AspisX2.PhysicalAccountState) → (key : solana_pubkey.Pubkey) → Prop :=
fun program state key =>
  (state key).copied_owner = program ∧
    AspisX2.history.page_bytes_are_zero (state key).copied_data.deref = Aeneas.Std.Result.ok Bool.false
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
def AspisContracts.EntryOwner : (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) →
  (root : AspisRefine.Payment.Execution21) → Prop :=
fun accounts root =>
  ∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
    accounts.index_usize i = Aeneas.Std.Result.ok a → (root.pre a.key).copied_owner = a.owner
```

## Source and axiom ledger

### AspisStateRawTargetAudit7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetAudit7.lean`, SHA256 `738ab435f1becee299cf4c7669cd49ed22899004b3cebf3fad0ec34114be07bf`, attempt `STATE-RAW-r7-AspisStateRawTargetAudit7-1794997609669169000`.

Declarations: .

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawTargets7

/-! Full signatures for the F4 ledger; no new theorem or runtime clause. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @AspisRefine.State.RawTargets7.fresh_safe7
#check @AspisRefine.State.RawTargets7.zeroed_safe7
#check @AspisRefine.State.RawTargets7.page_size7
#check @AspisRefine.State.RawTargets7.page_208_rejected7
#check @AspisRefine.State.RawTargets7.validated_page_safe7
#check @AspisRefine.State.RawTargets7.deposit_targets7
#check @AspisRefine.State.RawTargets7.initialize_targets7
#check @AspisRefine.State.RawTargets7.checkpoint_targets7
#check @AspisRefine.State.RawTargets7.planned_marker_safe_seeded7
#check @AspisRefine.State.RawTargets7.prepare_marker_safe_seeded7
#check @AspisRefine.State.RawTargets7.initialize_lane_safe7
#check @AspisRefine.State.RawTargets7.initialize_plan_safe7
#check @AspisRefine.State.RawTargets7.read_range_safe7
#check @AspisRefine.State.RawTargets7.checkpoint_target_safe7
#check @AspisRefine.State.RawTargets7.deposit_page_safe7
#check @AspisRefine.State.RawTargets7.terminal_page_safe7
#check @AspisRefine.State.RawTargets7.fitted_image_safe7
#check @AspisRefine.State.RawTargets7.deposit_lane_safe7
#check @AspisRefine.State.RawTargets7.terminal_lane_safe7
#check @AspisRefine.State.RawTargets7.terminal_targets7
#check @AspisRefine.State.RawTargets7.all_source_targets7
#check @AspisRefine.State.RawTargets7.f4_same_frame7
#print AspisRefine.State.RawTargets7.Safe7
#print AspisRefine.State.RawTargets7.Seeded7
#print AspisRefine.State.Fold8.ExistingMarker8
#print AspisRefine.State.Occupied
#print AspisRefine.State.Fold9.AllWriteBounds9
#print AspisContracts.EntryOwner
```

### AspisStateRawTargetChecks7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetChecks7.lean`, SHA256 `78817cecc4533f56af90cc023cb84927a0075a88028eb86c5662cb2a3cbc2cc9`, attempt `STATE-RAW-r7-AspisStateRawTargetChecks7-1794997021278047000`.

Declarations: `fresh_safe7` :18, `zeroed_safe7` :30, `page_size7` :46, `page_208_rejected7` :66, `validated_page_safe7` :81.

Compiled output / axiom audit:

```text
AspisRefine.State.RawTargets7.fresh_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (owner : a.owner = (before a.key).copied_owner) (expected : solana_pubkey.Pubkey) (size : Aeneas.Std.Usize)
  (prep : AspisX2.processor.FreshPdaPreparationV1)
  (h :
    AspisX2.processor.plan_fresh_program_pda a pool expected size =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok prep)),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.zeroed_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (h :
    AspisX2.pair_forest.account_is_zeroed_program_page a pool =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok Bool.true)),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.validated_page_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (la a : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (writable : Bool)
  (bump : Option Aeneas.Std.U8) (header : AspisX2.history.RootPageHeaderV1)
  (h :
    AspisX2.pair_forest.validate_lane_current_page pool la a lane writable bump =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok header)),
  AspisRefine.State.RawTargets7.Safe7 pool before a
'AspisRefine.State.RawTargets7.fresh_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawTargets7.zeroed_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawTargets7.page_size7' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawTargets7.page_208_rejected7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.result.Result.is_err,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.State.RawTargets7.validated_page_safe7' depends on axioms: [propext,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawBounds6
import AspisStateEntryOwner11
import AspisStateSeededMarker9

/-! Source admission checks used for F4. The state is the raw frame entry;
key exclusion obtained here is independent of any later primitive state. -/
noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

def Safe7 (pool : solana_pubkey.Pubkey) (before : PhysicalAccountState)
    (a : solana_account_info.AccountInfo) : Prop :=
  ¬ Fold8.ExistingMarker8 pool before a.key

theorem fresh_safe7
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (owner : a.owner = (before a.key).copied_owner)
    (expected : solana_pubkey.Pubkey) (size : Usize) (prep : processor.FreshPdaPreparationV1)
    (h : processor.plan_fresh_program_pda a pool expected size = .ok (.Ok prep)) :
    Safe7 pool before a := fun marker =>
  Runtime6.fresh_plan_excludes_occupied eqRow before borrow pool a owner expected size prep h marker.1

theorem zeroed_safe7
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (h : pair_forest.account_is_zeroed_program_page a pool = .ok (.Ok true)) :
    Safe7 pool before a := by
  intro marker
  unfold pair_forest.account_is_zeroed_program_page at h
  trace_steps h
  all_goals
    have bytes := borrow a _ _ _ (by assumption) (by assumption)
    dsimp only at bytes
    have nonzero := marker.1.2
    simp_all only [Result.ok.injEq, core.result.Result.Ok.injEq, Bool.false_eq_true]

theorem page_size7 :
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES = .ok 8256#usize := by
  simp only [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_HEADER_BYTES]
  have shift : (1#usize <<< 8#u8) = (Result.ok 256#usize) := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
    have small : 8 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    simp only [UScalar.ofNatCore_val_eq, UScalarTy.Usize_numBits_eq, small, ite_true]
    congr 1
    apply UScalar.val_eq_imp
    simp [UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt,
      show 256 < 2 ^ System.Platform.numBits by cases System.Platform.numBits_eq <;> simp_all]
  rw [shift]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_mul_result 32#usize 256#usize 8192#usize (by rfl)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result 64#usize 8192#usize 8256#usize (by rfl)

theorem page_208_rejected7 (bytes : Slice U8) (pool : solana_pubkey.Pubkey) (n : U64)
    (size : bytes.val.length = 208) (header : history.RootPageHeaderV1)
    (h : history.validate_root_page_bytes bytes pool n = .ok (.Ok header)) : False := by
  unfold history.validate_root_page_bytes at h
  rw [page_size7] at h
  simp only [bind_ok] at h
  have different : (Slice.len bytes != 8256#usize) = true := by
    apply bne_iff_ne.mpr
    intro same
    have values := congrArg UScalar.val same
    simp only [Slice.len, Usize.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, size] at values
    omega
  simp only [different,ite_true] at h
  trace_steps h

theorem validated_page_safe7
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (la a : solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (writable : Bool) (bump : Option U8)
    (header : history.RootPageHeaderV1)
    (h : pair_forest.validate_lane_current_page pool la a lane writable bump = .ok (.Ok header)) :
    Safe7 pool before a := by
  intro marker
  unfold pair_forest.validate_lane_current_page at h
  trace_steps h
  all_goals
    have bytes := borrow a _ _ _ (by assumption) (by assumption)
    dsimp only at bytes
    exact page_208_rejected7 _ _ _ (bytes ▸ marker.2.1) _ (by assumption)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @fresh_safe7
#check @zeroed_safe7
#check @validated_page_safe7
#print axioms fresh_safe7
#print axioms zeroed_safe7
#print axioms page_size7
#print axioms page_208_rejected7
#print axioms validated_page_safe7
end AspisRefine.State.RawTargets7
end
```

### AspisStateRawTargetDeposit7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetDeposit7.lean`, SHA256 `ff00f1fa48356f7dc0fe0ad9c52a336f0a58eb61aa24904bc1090443fead7dee`, attempt `STATE-RAW-r7-AspisStateRawTargetDeposit7-1794997419571317000`.

Declarations: `deposit_targets7` :19.

Compiled output / axiom audit:

```text
AspisRefine.State.RawTargets7.deposit_targets7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.depositTrace inst pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
'AspisRefine.State.RawTargets7.deposit_targets7' depends on axioms: [propext,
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
import AspisStateRawTargetStages7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

variable (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
include eqRow borrow owners

theorem deposit_targets7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : depositTrace inst pool accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    try casesm* Unit
    simp only [Result.ok.injEq] at *
    name_deposit_stage6 writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites
    obtain ⟨la,pi,pw,pe,pa,ll,pl,hla,hpage,hpa,hll,hpl,facts⟩ :=
      deposit_log_ranges accounts writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites (by assumption)
    obtain ⟨laneInput,lanePosition,laneSafe⟩ := deposit_lane_safe7 before borrow pool accounts writtenIndex createdLength
      selectedMode loadedInputs initialWrites finalWrites (by assumption)
    have laneEq := Result.ok_injective (lanePosition.symm.trans hla)
    have laneSafe' : Safe7 pool before la := by rw [← laneEq]; exact laneSafe
    obtain ⟨pageInput,pagePosition,pageSafe⟩ := deposit_page_safe7 eqRow before borrow pool accounts owners
      _ _ loadedInputs.lane loadedInputs.append.root_sequence selectedMode _ _ (by assumption) (by assumption)
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre,prepareSource,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post,settleSource,postEq⟩ := collect_inv _ Entry.pool _ initialWrites _ _ (by assumption)
    have preparedIndex := prepared_deposit_page_index (logged inst) pool accounts _ _ selectedMode rent
      _ _ writtenIndex createdLength prepareSource
    have selected : pi = selected_deposit_page selectedMode :=
      (deposit_page_write_index selectedMode writtenIndex la.key loadedInputs pi pw pe hpage).trans preparedIndex
    have pagePosition' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pagePosition
    have pageEq : pageInput = pa := Result.ok_injective (pagePosition'.symm.trans hpa)
    have pageSafe' : Safe7 pool before pa := by rw [← pageEq]; exact pageSafe
    have logPrefixEq : initialWrites = (pre ++ post).map Entry.pool := by
      rw [postEq,preEq]
      simp only [List.nil_append,List.map_append]
    intro a start stop bytes answer member
    rcases facts a start stop bytes answer member with old | good
    · rw [logPrefixEq] at old
      obtain ⟨call,_,bad⟩ := List.mem_map.mp old
      cases bad
    · rcases good.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact laneSafe'
      · exact pageSafe'

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_targets7
#print axioms deposit_targets7
end AspisRefine.State.RawTargets7
end
```

### AspisStateRawTargetInitialize7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetInitialize7.lean`, SHA256 `0894abe61be6a882093564330445d2993065a5514f0b1cadc0b845c3c5d597ca`, attempt `STATE-RAW-r7-AspisStateRawTargetInitialize7-1794997365204758000`.

Declarations: `initialize_targets7` :20, `checkpoint_targets7` :62.

Compiled output / axiom audit:

```text
AspisRefine.State.RawTargets7.initialize_targets7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.initializeTrace inst pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.checkpoint_targets7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.checkpointTrace inst pool accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
'AspisRefine.State.RawTargets7.initialize_targets7' depends on axioms: [propext,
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
'AspisRefine.State.RawTargets7.checkpoint_targets7' depends on axioms: [propext,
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
import AspisStateRawTargetPlans7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

variable (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
include eqRow borrow owners systemId

theorem initialize_targets7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst pool accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  have safe : ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → Safe7 pool before a := by
    unfold initializeTrace at h
    repeat' (trace_steps h; casesm _ × _)
    all_goals exact initialize_plan_safe7 eqRow before borrow pool accounts owners _ (by assumption)
  obtain ⟨created,master,lanes,pre,writes,_,_,logEq,facts⟩ :=
    initialize_source_facts eqRow inst pool system accounts data rent r s out systemId h
  intro a start stop bytes answer member
  rw [logEq] at member
  rcases List.mem_append.mp member with old | member
  · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
    cases bad
  · obtain ⟨slot,index,len,bound,idx,input,_⟩ := facts a start stop bytes answer member
    have same : index = slot := Result.ok_injective (idx.symm.trans (initialize_index slot bound))
    exact safe slot bound a (by rwa [← same])

open Lean Meta Elab Tactic in
elab "checkpoint_safe_fact7" eqRow:ident before:ident borrow:ident pool:ident owners:ident : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``pair_forest.plan_pair_forest_checkpoint_accounts_v1 do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let answer := rhs.getAppArgs.back!
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    let ma ← Term.exprToSyntax args[1]!
    let lanes ← Term.exprToSyntax args[2]!
    let ca ← Term.exprToSyntax args[3]!
    let plan ← Term.exprToSyntax answer.getAppArgs.back!
    let hp ← Term.exprToSyntax (mkFVar d.fvarId)
    evalTactic (← `(tactic| have checkpointSafe7 := checkpoint_target_safe7 $eqRow $before $borrow $pool
      $ma $ca ($owners _ _ (by assumption)) $lanes $plan $hp))
    return
  throwError "missing successful checkpoint plan"

theorem checkpoint_targets7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst pool accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  have cpSafe : ∀ ca, Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok ca →
      Safe7 pool before ca := by
    unfold checkpointTrace at h
    repeat' (trace_steps h; casesm _ × _)
    all_goals
      checkpoint_safe_fact7 eqRow before borrow pool owners
      intro ca input
      simp_all only [Result.ok.injEq]
  obtain ⟨ma,ca,cs,ms,ci,mi,pre,masterInput,checkpointInput,_,_,read,rc,rm,logEq,wc,wm⟩ :=
    checkpoint_source_facts eqRow inst pool system accounts data rent r s out systemId h
  intro a start stop bytes answer member
  rw [logEq] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with old | same | same
  · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
    cases bad
  · cases same
    exact cpSafe ca checkpointInput
  · cases same
    exact read_range_safe7 before borrow pool ma ms _ _ _ read rm (by simp [POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_targets7
#check @checkpoint_targets7
#print axioms initialize_targets7
#print axioms checkpoint_targets7
end AspisRefine.State.RawTargets7
end
```

### AspisStateRawTargetMarker7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetMarker7.lean`, SHA256 `85e7018015a316fceae567a8ff8034f4f9498f469ae64b5675136a1d0cb72a43`, attempt `STATE-RAW-r7-AspisStateRawTargetMarker7-1794997524939929000`.

Declarations: `planned_marker_safe_seeded7` :14, `prepare_marker_safe_seeded7` :37.

Compiled output / axiom audit:

```text
AspisRefine.State.RawTargets7.planned_marker_safe_seeded7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (owner : a.owner = (before a.key).copied_owner)
  (payload : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (h :
    AspisX2.nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool a payload =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok planned)),
  AspisRefine.State.RawTargets7.Safe7 pool before a ∧ AspisRefine.State.RawTargets7.Seeded7 pool a
@AspisRefine.State.RawTargets7.prepare_marker_safe_seeded7 : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R) (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtimeOut)),
  ∃ account,
    accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
      AspisRefine.State.RawTargets7.Safe7 pool before account ∧ AspisRefine.State.RawTargets7.Seeded7 pool account
'AspisRefine.State.RawTargets7.planned_marker_safe_seeded7' depends on axioms: [propext,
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
'AspisRefine.State.RawTargets7.prepare_marker_safe_seeded7' depends on axioms: [propext,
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
import AspisStateRawTargetChecks7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- Exact source address provenance; no off-curve or address-injectivity claim. -/
def Seeded7 (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo) : Prop :=
  ∃ master encoding address seed text,
    nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (address,seed)) ∧
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a.key address = .ok false ∧
    solana_pubkey.Pubkey.create_with_seed master text pool = .ok (.Ok address)

theorem planned_marker_safe_seeded7
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (owner : a.owner = (before a.key).copied_owner)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool a payload = .ok (.Ok planned)) :
    Safe7 pool before a ∧ Seeded7 pool a := by
  obtain ⟨prep,hc⟩ := plan_has_classifier pool a payload planned h
  refine ⟨fun old => classifier_excludes_occupied eqRow before borrow pool a owner prep hc old.1,?_⟩
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  trace_steps h
  all_goals
    obtain ⟨master,encoding,address,seed,ha,hn⟩ : ∃ master encoding address seed,
        nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (address,seed)) ∧
        core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a.key address = .ok false := by
      exact ⟨_,_,_,_,by assumption,by assumption⟩
    obtain ⟨text,seeded⟩ := Fold9.marker_address_is_seeded9 pool master encoding seed address ha
    exact ⟨master,encoding,address,seed,text,ha,hn,seeded⟩

theorem prepare_marker_safe_seeded7 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ account, Slice.index_usize accounts layout.marker_index = .ok account ∧
      Safe7 pool before account ∧ Seeded7 pool account := by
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
      refine ⟨_,by assumption,?_⟩
      exact planned_marker_safe_seeded7 eqRow before borrow pool _ (owners _ _ (by assumption)) _ _ (by assumption)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @planned_marker_safe_seeded7
#check @prepare_marker_safe_seeded7
#print axioms planned_marker_safe_seeded7
#print axioms prepare_marker_safe_seeded7
end AspisRefine.State.RawTargets7
end
```

### AspisStateRawTargetPlans7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetPlans7.lean`, SHA256 `0c451937dfed698567554423cd72c4f4a6459aecaa05fb343a30de8961fe4614`, attempt `STATE-RAW-r7-AspisStateRawTargetPlans7-1794997160124678000`.

Declarations: `initialize_lane_safe7` :18, `initialize_plan_safe7` :52, `read_range_safe7` :109, `checkpoint_target_safe7` :120, `deposit_page_safe7` :130, `terminal_page_safe7` :155.

Compiled output / axiom audit:

```text
AspisRefine.State.RawTargets7.read_range_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo) (len start stop : Aeneas.Std.Usize)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (read : AspisX2.pair_forest.account_data_len_v1 a = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len))
  (range : AspisRefine.Pool.VaultConfig.Write6.Checked len start stop bytes) (large : 208 < ↑stop),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.checkpoint_target_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (ma ca : AspisX2.solana_account_info.AccountInfo)
  (owner : ca.owner = (before ca.key).copied_owner) (lanes : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1)
  (h :
    AspisX2.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool ma lanes ca =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan)),
  AspisRefine.State.RawTargets7.Safe7 pool before ca
AspisRefine.State.RawTargets7.deposit_page_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (la current : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (sequence : Aeneas.Std.U64)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (tokenStart count : Aeneas.Std.Usize)
  (currentInput :
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = Aeneas.Std.Result.ok current)
  (h :
    AspisX2.pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (mode, tokenStart, count))),
  ∃ page,
    accounts.index_usize (AspisRefine.Pool.VaultConfig.Write6.selected_deposit_page mode) = Aeneas.Std.Result.ok page ∧
      AspisRefine.State.RawTargets7.Safe7 pool before page
AspisRefine.State.RawTargets7.terminal_page_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (withdrawal : Bool)
  (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (h :
    AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts lane withdrawal hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout)),
  ∃ page,
    accounts.index_usize (AspisRefine.Pool.VaultConfig.Write6.selected_terminal_page layout) =
        Aeneas.Std.Result.ok page ∧
      AspisRefine.State.RawTargets7.Safe7 pool before page
'AspisRefine.State.RawTargets7.read_range_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawTargets7.checkpoint_target_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawTargets7.deposit_page_safe7' depends on axioms: [propext,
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
'AspisRefine.State.RawTargets7.terminal_page_safe7' depends on axioms: [propext,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawTargets7.initialize_lane_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool master : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (owner : a.owner = (before a.key).copied_owner) (id : Aeneas.Std.U8) (prep : AspisX2.processor.FreshPdaPreparationV1)
  (bump : Aeneas.Std.U8)
  (h :
    AspisX2.pair_forest.plan_initialize_lane_v1 pool master a id =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (prep, bump))),
  AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.initialize_plan_safe7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (plan : AspisX2.pair_forest.InitializePlanV1)
  (h :
    AspisX2.pair_forest.plan_initialize_accounts_v1 pool accounts =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (slot : Aeneas.Std.Usize),
  ↑slot < 9 →
    ∀ (a : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize slot = Aeneas.Std.Result.ok a → AspisRefine.State.RawTargets7.Safe7 pool before a
'AspisRefine.State.RawTargets7.initialize_lane_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawTargets7.initialize_plan_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawTargetChecks7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

variable (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey)

include eqRow borrow

theorem initialize_lane_safe7 (master : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (owner : a.owner = (before a.key).copied_owner)
    (id : U8) (prep : processor.FreshPdaPreparationV1) (bump : U8)
    (h : pair_forest.plan_initialize_lane_v1 pool master a id = .ok (.Ok (prep,bump))) :
    Safe7 pool before a := by
  unfold pair_forest.plan_initialize_lane_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals exact fresh_safe7 eqRow before borrow pool a owner _ _ _ (by assumption)

open Lean Meta Elab Tactic in
elab "collect_safe7" eqRow:ident before:ident borrow:ident pool:ident owners:ident : tactic => withMainContext do
  let mut cmds : Array Syntax := #[]
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    let rhs := ty.getAppArgs[2]!.consumeMData
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    unless returned.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    let hp ← Term.exprToSyntax (mkFVar decl.fvarId)
    let f := lhs.getAppFn.constName?
    if f == some ``processor.plan_fresh_program_pda then
      let a ← Term.exprToSyntax args[0]!
      cmds := cmds.push (← `(tactic| have targetSafe7 := fresh_safe7 $eqRow $before $borrow $pool $a
        ($owners _ _ (by assumption)) _ _ _ $hp))
    if f == some ``pair_forest.plan_initialize_lane_v1 then
      let a ← Term.exprToSyntax args[2]!
      cmds := cmds.push (← `(tactic| have targetSafe7 := initialize_lane_safe7 $eqRow $before $borrow $pool _ $a
        ($owners _ _ (by assumption)) _ _ _ $hp))
  for cmd in cmds do evalTactic cmd

theorem initialize_plan_safe7 (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_initialize_accounts_v1 pool accounts = .ok (.Ok plan)) :
    ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → Safe7 pool before a := by
  unfold pair_forest.plan_initialize_accounts_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,
initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
      initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
      initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
      initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
      initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
      initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
      initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
      initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
    collect_safe7 eqRow before borrow pool owners
    clear_write_tails6
    intro slot bound a input
    have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
        slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
    rcases casesSlot with slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue
    · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]

omit eqRow in
theorem read_range_safe7 (a : solana_account_info.AccountInfo) (len start stop : Usize)
    (bytes : Slice U8)
    (read : pair_forest.account_data_len_v1 a = .ok (.Ok len))
    (range : Checked len start stop bytes) (large : 208 < stop.val) :
    Safe7 pool before a := by
  intro marker
  have size := account_data_length before borrow a len read
  have markerSize := marker.2.1
  have fits := range.2.2
  omega

theorem checkpoint_target_safe7 (ma ca : solana_account_info.AccountInfo)
    (owner : ca.owner = (before ca.key).copied_owner)
    (lanes : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool ma lanes ca = .ok (.Ok plan)) :
    Safe7 pool before ca := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at h
  trace_steps h
  all_goals exact fresh_safe7 eqRow before borrow pool ca owner _ _ _ (by assumption)

theorem deposit_page_safe7
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (la current : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
    (sequence : U64) (mode : pair_forest.PairForestDepositPageModeV1) (tokenStart count : Usize)
    (currentInput : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok current)
    (h : pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence = .ok (.Ok (mode,tokenStart,count))) :
    ∃ page, Slice.index_usize accounts (selected_deposit_page mode) = .ok page ∧
      Safe7 pool before page := by
  unfold pair_forest.select_deposit_page_mode_v1 at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    simp only [selected_deposit_page]
    first
    | (refine ⟨current,currentInput,?_⟩
       exact fresh_safe7 eqRow before borrow pool current (owners _ _ currentInput) _ _ _ (by assumption))
    | (refine ⟨current,currentInput,?_⟩
       exact validated_page_safe7 before borrow pool la current lane _ _ _ (by assumption))
    | (refine ⟨_,by assumption,?_⟩
       exact fresh_safe7 eqRow before borrow pool _ (owners _ _ (by assumption)) _ _ _ (by assumption))

omit eqRow in
theorem terminal_page_safe7
    (accounts : Slice solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (withdrawal : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts lane withdrawal hints = .ok (.Ok layout)) :
    ∃ page, Slice.index_usize accounts (selected_terminal_page layout) = .ok page ∧ Safe7 pool before page := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [lift,bind_ok] at h
  layout_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    simp only [selected_terminal_page]
    refine ⟨_,by assumption,?_⟩
    first
    | exact zeroed_safe7 before borrow pool _ (by assumption)
    | exact validated_page_safe7 before borrow pool _ _ lane _ _ _ (by assumption)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @read_range_safe7
#check @checkpoint_target_safe7
#check @deposit_page_safe7
#check @terminal_page_safe7
#print axioms read_range_safe7
#print axioms checkpoint_target_safe7
#print axioms deposit_page_safe7
#print axioms terminal_page_safe7
#check @initialize_lane_safe7
#check @initialize_plan_safe7
#print axioms initialize_lane_safe7
#print axioms initialize_plan_safe7
end AspisRefine.State.RawTargets7
end
```

### AspisStateRawTargetStages7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetStages7.lean`, SHA256 `c2180fe24b0225cf30233e39e2f1e47073b0a41e563beae573656474d3f56360`, attempt `STATE-RAW-r7-AspisStateRawTargetStages7-1794997240148805000`.

Declarations: `fitted_image_safe7` :16, `deposit_lane_safe7` :27, `terminal_lane_safe7` :42.

Compiled output / axiom audit:

```text
AspisRefine.State.RawTargets7.fitted_image_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) {n : Aeneas.Std.Usize} (a : AspisX2.solana_account_info.AccountInfo)
  (image : Aeneas.Std.Array Aeneas.Std.U8 n) (len start stop : Aeneas.Std.Usize)
  (read : AspisX2.pair_forest.account_data_len_v1 a = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len))
  (fit : AspisX2.pair_forest.write_range_fits_v1 len start stop image.to_slice.len = Aeneas.Std.Result.ok Bool.true)
  (large : 208 < ↑n), AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.deposit_lane_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) {R : Type} (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (writable : Aeneas.Std.Usize) (created : Option Aeneas.Std.Usize)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (inputs : AspisX2.pair_forest.DepositInputsV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.depositWrites accounts writable created mode inputs initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ a,
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok a ∧
      AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.terminal_lane_safe7 : ∀ (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) {R : Type} (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.terminalWrites accounts layout lane verified image created initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ a, accounts.index_usize 2#usize = Aeneas.Std.Result.ok a ∧ AspisRefine.State.RawTargets7.Safe7 pool before a
'AspisRefine.State.RawTargets7.fitted_image_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawTargets7.deposit_lane_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawTargets7.terminal_lane_safe7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawTargetPlans7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

variable (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey)
include borrow

theorem fitted_image_safe7 {n : Usize} (a : solana_account_info.AccountInfo)
    (image : Array U8 n) (len start stop : Usize)
    (read : pair_forest.account_data_len_v1 a = .ok (.Ok len))
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len (Array.to_slice image)) = .ok true)
    (large : 208 < n.val) : Safe7 pool before a := by
  have checked := range_facts _ _ _ _ fit
  apply read_range_safe7 before borrow pool a len start stop _ read checked
  have imageSize : (Array.to_slice image).val.length = n.val := by simp
  have width := checked.2.1
  omega

theorem deposit_lane_safe7 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (writable : Usize)
    (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (),out)) :
    ∃ a, Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok a ∧ Safe7 pool before a := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    refine ⟨_,by assumption,?_⟩
    exact fitted_image_safe7 before borrow pool _ inputs.next_lane_image _ _ _ (by assumption) (by assumption) (by decide)

theorem terminal_lane_safe7 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : PoolV1PairForestLaneStateV1) (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    ∃ a, Slice.index_usize accounts 2#usize = .ok a ∧ Safe7 pool before a := by
  unfold terminalWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    refine ⟨_,by assumption,?_⟩
    exact fitted_image_safe7 before borrow pool _ verified.next_lane_image _ _ _ (by assumption) (by assumption) (by decide)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @fitted_image_safe7
#check @deposit_lane_safe7
#check @terminal_lane_safe7
#print axioms fitted_image_safe7
#print axioms deposit_lane_safe7
#print axioms terminal_lane_safe7
end AspisRefine.State.RawTargets7
end
```

### AspisStateRawTargetTerminal7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargetTerminal7.lean`, SHA256 `b743e4525cf13ca7b3c3e08a80e0a0cfd13a2597e03b25e77e1a8fefa61fd8a5`, attempt `STATE-RAW-r7-AspisStateRawTargetTerminal7-1794997565711966000`.

Declarations: `terminal_targets7` :13.

Compiled output / axiom audit:

```text
@AspisRefine.State.RawTargets7.terminal_targets7 : ∀ {R : Type} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.run inst pool accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.State.RawTargets7.Safe7 pool before a
'AspisRefine.State.RawTargets7.terminal_targets7' depends on axioms: [propext,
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
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawTargetStages7
import AspisStateRawTargetMarker7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

/-- Includes the final WRITE to the selected fresh marker. Admission excludes
that account from the old-marker set; the required new WRITE is retained. -/
theorem terminal_targets7 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (inst : processor.PoolCpiRuntimeV1 R) (data : Slice U8) (slot : U64)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : run inst pool accounts data slot rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,marker,plan,created,r1,verified,host1,master,image,l1,l2,l3,hload,hp,hv,hs,hw⟩ :=
      terminal_source_stages inst pool accounts data slot rent r _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,hprep,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    simp only [List.nil_append] at hl1
    have layoutSource := prepare_layout_call (logged inst) pool accounts inputs rent (r,[]) (r1,pre)
      layout marker plan created hprep
    obtain ⟨markerInput,markerPosition,markerSafe,markerSeeded⟩ :=
      prepare_marker_safe_seeded7 eqRow before borrow (logged inst) pool accounts owners inputs rent
        (r,[]) (r1,pre) layout marker plan created hprep
    obtain ⟨pageInput,pagePosition,pageSafe⟩ := terminal_page_safe7 before borrow pool accounts inputs.lane
      inputs.withdrawal inputs.hints layout layoutSource
    obtain ⟨laneInput,lanePosition,laneSafe⟩ := terminal_lane_safe7 before borrow pool accounts layout inputs.lane
      verified image created l3 _ hw
    obtain ⟨la,pi,pw,pe,pa,ma,ll,pl,ml,hla,hpage,hpa,hma,hll,hpl,hml,facts⟩ :=
      terminal_log_ranges accounts layout inputs.lane verified image created l3 _ hw
    have laneEq := Result.ok_injective (lanePosition.symm.trans hla)
    have laneSafe' : Safe7 pool before la := by rw [← laneEq]; exact laneSafe
    have selected := terminal_page_selected_index layout la.key inputs.lane.tree.root
      verified.authenticated.value.verified_afterstate pi pw pe hpage
    have pagePosition' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pagePosition
    have pageEq := Result.ok_injective (pagePosition'.symm.trans hpa)
    have pageSafe' : Safe7 pool before pa := by rw [← pageEq]; exact pageSafe
    have markerEq := Result.ok_injective (markerPosition.symm.trans hma)
    have markerSafe' : Safe7 pool before ma := by rw [← markerEq]; exact markerSafe
    obtain ⟨ix,infos,p,d,hi,hl2⟩ := verifyTrace_log _ _ _ _ _ _ _ _ _ _ hv
    unfold settleTrace at hs
    obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    intro a start stop bytes answer member
    rcases facts a start stop bytes answer member with old | good
    · rw [hl3,hl2,hl1] at old
      simp only [List.mem_append,List.mem_singleton] at old
      rcases old with (old | bad) | old
      · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
      · cases bad
      · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
    · rcases good.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact laneSafe'
      · exact pageSafe'
      · exact markerSafe'

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_targets7
#print axioms terminal_targets7
end AspisRefine.State.RawTargets7
end
```

### AspisStateRawTargets7.lean

Source `docs/research/future-version/lean/refine/AspisStateRawTargets7.lean`, SHA256 `bce9746e48891281c0b153fef7b0b58a32dc452416ef0ddf4a41f69f6fe77ad8`, attempt `STATE-RAW-r7-AspisStateRawTargets7-1794997576480460000`.

Declarations: `all_source_targets7` :15, `f4_same_frame7` :36.

Compiled output / axiom audit:

```text
@AspisRefine.State.RawTargets7.all_source_targets7 : ∀ {R : Type} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (pool system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (owners : AspisRefine.State.Fold8.EntryOwner8 accounts before)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind)
  (log : List (AspisRefine.Pool.Combined30.Entry R))
  (source : AspisRefine.Pool.VaultConfig.Write6.SourceLog inst pool accounts kind log)
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ log →
    AspisRefine.State.RawTargets7.Safe7 pool before a
AspisRefine.State.RawTargets7.f4_same_frame7 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
  (system : solana_pubkey.Pubkey) (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)),
  exec ix before = Option.some after ∧
    ∃ kind log,
      AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log) ∧
        AspisRefine.Pool.VaultConfig.Write6.SourceLog solana pool accounts kind log ∧
          after = AspisRefine.Pool.Faithful31.fold u s v w before log ∧ ⋯
'AspisRefine.State.RawTargets7.all_source_targets7' depends on axioms: [propext,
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
'AspisRefine.State.RawTargets7.f4_same_frame7' depends on axioms: [propext,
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
import AspisStateRawTargetInitialize7
import AspisStateRawTargetDeposit7
import AspisStateRawTargetTerminal7

/-! F4 only: source-derived WRITE target exclusion on the same complete raw
frame as F3. This does not assert preservation by CPIs or compose F5. -/
noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem all_source_targets7 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (inst : processor.PoolCpiRuntimeV1 R) (kind : HandlerKind) (log : List (Entry R))
    (source : SourceLog inst pool accounts kind log) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log → Safe7 pool before a := by
  cases source with
  | «initialize» data rent r s log h =>
    exact initialize_targets7 eqRow before borrow pool system accounts owners systemId inst data rent r s log h
  | checkpoint data rent r s log h =>
    exact checkpoint_targets7 eqRow before borrow pool system accounts owners systemId inst data rent r s log h
  | deposit data rent r s log h =>
    exact deposit_targets7 eqRow before borrow pool accounts owners inst data rent r s log h
  | terminal data slot rent r s log h =>
    exact terminal_targets7 eqRow before borrow pool accounts owners inst data slot rent r s log h

theorem f4_same_frame7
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
    (system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    ∃ kind log, processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      SourceLog solana pool accounts kind log ∧
      after = fold u s v w before log ∧ AllWriteBounds9 u s v w before log ∧
      ∀ prior tail account start stop bytes answer,
        log = prior ++ .WRITE account start stop bytes answer :: tail →
        ∀ marker, Fold8.ExistingMarker8 pool before marker →
        account.key ≠ marker ∧
        w account start stop bytes (fold u s v w before prior) marker =
          fold u s v w before prior marker ∧
        after = fold u s v w
          (w account start stop bytes (fold u s v w before prior)) tail := by
  obtain ⟨raw,kind,log,computed,source,endpoint,bounds,suffix⟩ :=
    RawBounds6.f3_same_frame6 eqRow clone builders metas createMeta allocateMeta assignMeta transfer
      createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible
      invoke verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow
      pool writes exec ix program accounts signers after body complete outcome faithful
  have owners : Fold8.EntryOwner8 accounts before := Initialize11.entry_owner_compat11 accounts
    (.call ix accounts signers before after true body) entryOwner
  have targets := all_source_targets7 eqRow before borrow pool system accounts owners systemId solana kind log source
  refine ⟨raw,kind,log,computed,source,endpoint,bounds,?_⟩
  intro prior tail account start stop bytes answer split marker old
  have member : .WRITE account start stop bytes answer ∈ log := by
    rw [split]
    exact List.mem_append_right _ (List.mem_cons_self)
  have different : account.key ≠ marker := by
    intro same
    apply targets account start stop bytes answer member
    rwa [same]
  obtain ⟨_,startBound,sizeBound,stopBound,success⟩ := bounds prior tail account start stop bytes answer split
  have frame := (writeBoundary account start stop bytes (fold u s v w before prior)
    startBound sizeBound stopBound success).2.2.2 marker (Ne.symm different)
  exact ⟨different,frame,suffix prior tail account start stop bytes answer split⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @all_source_targets7
#check @f4_same_frame7
#print axioms all_source_targets7
#print axioms f4_same_frame7
end AspisRefine.State.RawTargets7
end
```
