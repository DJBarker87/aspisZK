# STATE round 11 — exact successful compiler output

Status: target not yet established. These are partial results, not the all-handler or double-spend theorem.

## AspisStateEntryOwner11

Attempt: `STATE1-r11-entryowner11-1794985584630069000`.

```text
AspisRefine.State.Initialize11.entry_owner_compat11 : ∀
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (root : AspisRefine.Payment.Execution21)
  (entryOwner : AspisContracts.EntryOwner accounts root), AspisRefine.State.Fold8.EntryOwner8 accounts root.pre
AspisRefine.State.Initialize11.initialize_root_vault_exclusion11 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (root : AspisRefine.Payment.Execution21)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (root.pre key).copied_data.deref)
  (program system : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (programDistinct : program ≠ system) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (entryOwner : AspisContracts.EntryOwner accounts root) (plan : AspisX2.pair_forest.InitializePlanV1)
  (planned :
    AspisX2.pair_forest.plan_initialize_accounts_v1 program accounts =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan)),
  ∃ mint account,
    accounts.index_usize 9#usize = Aeneas.Std.Result.ok mint ∧
      accounts.index_usize 10#usize = Aeneas.Std.Result.ok account ∧
        ¬AspisRefine.State.Fold8.ExistingMarker8 program root.pre account.key
'AspisRefine.State.Initialize11.entry_owner_compat11' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Initialize11.initialize_root_vault_exclusion11' depends on axioms: [propext,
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

## AspisStateInitializeExclusion11

Attempt: `STATE1-r11-initializeexclusion11-1794985044779359000`.

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/round11/src/AspisStateInitializeExclusion11.lean:59:56: warning: Unused tactic linter: `exact ()` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/state-rekey/round11/src/AspisStateInitializeExclusion11.lean:59:56: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
AspisRefine.State.Initialize11.initialized_empty_reads_token11 : ∀ (program pool mint : solana_pubkey.Pubkey)
  (account : AspisX2.solana_account_info.AccountInfo)
  (accepted :
    AspisX2.processor.require_initialized_empty_vault program pool mint account =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisRefine.State.Fold9.ReadToken9 account
AspisRefine.State.Initialize11.vault_plan_excludes_marker11 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (program pool mint system : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (programDistinct : program ≠ system) (account : AspisX2.solana_account_info.AccountInfo)
  (ownerRead : account.owner = (before account.key).copied_owner) (preparation : AspisX2.processor.VaultPreparationV1)
  (accepted :
    AspisX2.processor.plan_vault_initialization program pool mint account =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)),
  ¬AspisRefine.State.Fold8.ExistingMarker8 program before account.key
'AspisRefine.State.Initialize11.initialized_empty_reads_token11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Initialize11.vault_plan_excludes_marker11' depends on axioms: [propext,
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

## AspisStateInitializeLog11

Attempt: `STATE1-r11-initializelog11-1794985365109582000`.

```text
@AspisRefine.State.Initialize11.initialize_computed_token11 : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (r out : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)) (program pool : solana_pubkey.Pubkey)
  (mint account token payer system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (h :
    AspisX2.processor.initialize_vault_account (AspisRefine.Pool.Logged28.logged inst) (r, []) program pool mint account
        token payer payerOwner system AspisX2.processor.VaultPreparationV1.CreateAndInitialize =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out, log)),
  ∃ prior pre ix copy,
    inst.invoke_copy_v1 prior ix (Aeneas.Std.Array.make 3#usize [account, mint, token] ⋯).to_slice 0#usize =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, out) ∧
      log =
          pre ++
            [AspisRefine.Pool.Logged28.CallRecord.invoke_copy_v1 prior out ix
                (Aeneas.Std.Array.make 3#usize [account, mint, token] ⋯).to_slice 0#usize
                (Aeneas.Std.core.result.Result.Ok copy)] ∧
        ∀ (key : solana_pubkey.Pubkey), AspisX2.instructionWritable ix key ↔ key = account.key
@AspisRefine.State.Initialize11.initialize_computed_marker_exclusion11 : ∀ {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (program pool systemIdKey : solana_pubkey.Pubkey)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok systemIdKey)
  (programDistinct : program ≠ systemIdKey) (r out : R) (log : List (AspisRefine.Pool.Logged28.CallRecord R))
  (mint account token payer system : AspisX2.solana_account_info.AccountInfo)
  (ownerRead : account.owner = (before account.key).copied_owner)
  (planned :
    AspisX2.processor.plan_vault_initialization program pool mint.key account =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok AspisX2.processor.VaultPreparationV1.CreateAndInitialize))
  (payerOwner : solana_pubkey.Pubkey)
  (h :
    AspisX2.processor.initialize_vault_account (AspisRefine.Pool.Logged28.logged inst) (r, []) program pool mint account
        token payer payerOwner system AspisX2.processor.VaultPreparationV1.CreateAndInitialize =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out, log)),
  ∃ prior pre ix copy,
    inst.invoke_copy_v1 prior ix (Aeneas.Std.Array.make 3#usize [account, mint, token] ⋯).to_slice 0#usize =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, out) ∧
      log =
          pre ++
            [AspisRefine.Pool.Logged28.CallRecord.invoke_copy_v1 prior out ix
                (Aeneas.Std.Array.make 3#usize [account, mint, token] ⋯).to_slice 0#usize
                (Aeneas.Std.core.result.Result.Ok copy)] ∧
        ∀ (key : solana_pubkey.Pubkey),
          AspisRefine.State.Fold8.ExistingMarker8 program before key → ¬AspisX2.instructionWritable ix key
'AspisRefine.State.Initialize11.initialize_computed_token11' depends on axioms: [propext,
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
'AspisRefine.State.Initialize11.initialize_computed_marker_exclusion11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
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

## AspisStateInitializePlan11

Attempt: `STATE1-r11-initializeplan11-1794985569131645000`.

```text
AspisRefine.State.Initialize11.initialize_plan_vault11 : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (plan : AspisX2.pair_forest.InitializePlanV1)
  (h :
    AspisX2.pair_forest.plan_initialize_accounts_v1 program accounts =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan)),
  ∃ mint account,
    accounts.index_usize 9#usize = Aeneas.Std.Result.ok mint ∧
      accounts.index_usize 10#usize = Aeneas.Std.Result.ok account ∧
        AspisX2.processor.plan_vault_initialization program plan.expected_master mint.key account =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan.vault_preparation)
'AspisRefine.State.Initialize11.initialize_plan_vault11' depends on axioms: [propext,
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
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## AspisStateInitializeToken11

Attempt: `STATE1-r11-initializetoken11-1794985295531595000`.

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/round11/src/AspisStateInitializeToken11.lean:71:17: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/state-rekey/round11/src/AspisStateInitializeToken11.lean:78:17: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp only [bind_ok] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
@AspisRefine.State.Initialize11.initialize_token_call11 : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (r out : R) (program pool : solana_pubkey.Pubkey)
  (mint account token payer system : AspisX2.solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
  (h :
    AspisX2.processor.initialize_vault_account inst r program pool mint account token payer payerOwner system
        AspisX2.processor.VaultPreparationV1.CreateAndInitialize =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ prior ix copy,
    inst.invoke_copy_v1 prior ix (Aeneas.Std.Array.make 3#usize [account, mint, token] ⋯).to_slice 0#usize =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, out) ∧
      ∀ (key : solana_pubkey.Pubkey), AspisX2.instructionWritable ix key ↔ key = account.key
'AspisRefine.State.Initialize11.initialize_token_call11' depends on axioms: [propext,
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

## AspisStateSystemFunding11

Attempt: `STATE1-r11-systemfunding11-1794984783264092000`.

```text
@AspisRefine.State.Funding11.payer_exclusion11 : ∀ {R : Type} (call : AspisRefine.Pool.Logged28.CallRecord R)
  (before : AspisX2.PhysicalAccountState)
  (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
  (system payer target key : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (foreignOwner : (before key).copied_owner ≠ system),
  payer ≠ key
@AspisRefine.State.Funding11.seeded_marker_payer_exclusion11 : ∀ {R : Type}
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
  (program system payer target key : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (programDistinct : program ≠ system)
  (marker : AspisRefine.State.Fold8.ExistingMarker8 program before key), payer ≠ key
@AspisRefine.State.Funding11.marker_alias_forces_system11 : ∀ {R : Type} (call : AspisRefine.Pool.Logged28.CallRecord R)
  (before : AspisX2.PhysicalAccountState)
  (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
  (program system payer target key : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call)
  (marker : AspisRefine.State.Fold8.ExistingMarker8 program before key) (same : payer = key), program = system
@AspisRefine.State.Funding11.system_marker_fields11 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (program system payer target key : solana_pubkey.Pubkey) (config debit : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config debit)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (programDistinct : program ≠ system)
  (marker : AspisRefine.State.Fold8.ExistingMarker8 program before key),
  (AspisRefine.Pool.Faithful31.poolEffect u s before call key).copied_owner = (before key).copied_owner ∧
    (↑(AspisRefine.Pool.Faithful31.poolEffect u s before call key).copied_data.deref).length =
        (↑(before key).copied_data.deref).length ∧
      (AspisRefine.Pool.Faithful31.poolEffect u s before call key).copied_data = (before key).copied_data
@AspisRefine.State.Funding11.system_funding_marker_unchanged11 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
  (program system payer target key : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (programDistinct : program ≠ system)
  (marker : AspisRefine.State.Fold8.ExistingMarker8 program before key) (freshTarget : key ≠ target),
  AspisRefine.Pool.Faithful31.poolEffect u s before call key = before key
'AspisRefine.State.Funding11.payer_exclusion11' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.State.Funding11.seeded_marker_payer_exclusion11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.State.Funding11.marker_alias_forces_system11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.State.Funding11.system_marker_fields11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.State.Funding11.system_funding_marker_unchanged11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
```
