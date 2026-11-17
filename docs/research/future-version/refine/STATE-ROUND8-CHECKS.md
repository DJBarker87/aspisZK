# STATE round 8 — compiler output

Status: target not yet established. RuntimeAtomic6 is a named **unadopted** hypothesis with the owner, unused here.

The all-handler marker-preservation theorem is not delivered.

## AspisStatePayerBoundary8 — STATE1-r8-boundary-04

```text
def AspisRefine.State.Fold8.EntryOwner8 : (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) →
  (state : AspisX2.PhysicalAccountState) → Prop :=
fun accounts state =>
  ∀ (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
    accounts.index_usize i = Aeneas.Std.Result.ok account → account.owner = (state account.key).copied_owner
def AspisRefine.State.Fold8.ExistingMarker8 : (program : solana_pubkey.Pubkey) →
  (state : AspisX2.PhysicalAccountState) → (key : solana_pubkey.Pubkey) → Prop :=
fun program state key =>
  AspisRefine.State.Occupied program state key ∧
    (↑(state key).copied_data.deref).length = 208 ∧
      ∃ payload,
        AspisX2.aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker (state key).copied_data.deref =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok payload)
AspisRefine.State.Fold8.fresh_target_excludes_marker8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (state : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (state key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (entryOwner : AspisRefine.State.Fold8.EntryOwner8 accounts state) (index : Aeneas.Std.Usize)
  (account : AspisX2.solana_account_info.AccountInfo)
  (passed : accounts.index_usize index = Aeneas.Std.Result.ok account) (expected : solana_pubkey.Pubkey)
  (bytes : Aeneas.Std.Usize) (preparation : AspisX2.processor.FreshPdaPreparationV1)
  (accepted :
    AspisX2.processor.plan_fresh_program_pda account program expected bytes =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)),
  ¬AspisRefine.State.Fold8.ExistingMarker8 program state account.key
AspisRefine.State.Fold8.payer_marker_owner8 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (state : AspisX2.PhysicalAccountState) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (entryOwner : AspisRefine.State.Fold8.EntryOwner8 accounts state) (index : Aeneas.Std.Usize)
  (payer system : AspisX2.solana_account_info.AccountInfo)
  (passed : accounts.index_usize index = Aeneas.Std.Result.ok payer)
  (marker : AspisRefine.State.Fold8.ExistingMarker8 program state payer.key)
  (accepted :
    AspisX2.processor.require_payer_and_system_program payer system =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok program
AspisRefine.State.Fold8.borrowed_token_excludes_marker8 : ∀ (state : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (state key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (account : AspisX2.solana_account_info.AccountInfo)
  (guard : AspisX2.core.cell.Ref (Aeneas.Std.Slice Aeneas.Std.U8))
  (release :
    Aeneas.Std.core.result.Result (AspisX2.core.cell.Ref (Aeneas.Std.Slice Aeneas.Std.U8))
        AspisX2.solana_program_error.ProgramError →
      Unit)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8) (token : AspisX2.vault.LegacyTokenAccountV1)
  (read : account.try_borrow_data = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok guard, release))
  (deref : AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = Aeneas.Std.Result.ok bytes)
  (parsed :
    AspisX2.vault.parse_legacy_token_account_v1 bytes = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok token)),
  ¬AspisRefine.State.Fold8.ExistingMarker8 program state account.key
'AspisRefine.State.Fold8.fresh_target_excludes_marker8' depends on axioms: [propext,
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
'AspisRefine.State.Fold8.payer_marker_owner8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.State.Fold8.borrowed_token_excludes_marker8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## AspisStateWriteExclusion8 — STATE1-r8-write-01

```text
AspisRefine.State.Fold8.checked_write_marker_frame8 : ∀ (post : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (account : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8) (len : Aeneas.Std.Usize)
  (lengthRead :
    AspisX2.pair_forest.account_data_len_v1 account = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len))
  (nonMarkerSize : ↑len ≠ 208)
  (fit : AspisX2.pair_forest.write_range_fits_v1 len start stop bytes.len = Aeneas.Std.Result.ok Bool.true)
  (success :
    AspisX2.account_write.write_account_data_v1 account start stop bytes =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (key : solana_pubkey.Pubkey),
  AspisRefine.State.Fold8.ExistingMarker8 program before key → post account start stop bytes before key = before key
AspisRefine.State.Fold8.forest_image_sizes_exclude_marker8 : ∀ (len : Aeneas.Std.Usize)
  (forestSize : len = 384#usize ∨ len = 768#usize), ↑len ≠ 208
'AspisRefine.State.Fold8.checked_write_marker_frame8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Fold8.forest_image_sizes_exclude_marker8' depends on axioms: [propext, Classical.choice, Quot.sound]
```
