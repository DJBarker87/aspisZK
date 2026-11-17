import AspisStateWriteLogs5
import AspisVaultPrimitive3
import AspisPoolWithdrawalDelta
import AspisPoolWriteRanges

/-! Round 6. Source checks and exact WRITE suffixes. These are source-helper
results; a source length is not identified with a physical prefix by naming it. -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
open AspisRefine.State.Log5

theorem program_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey)
    (writable : Bool)
    (h : history.require_program_account account program writable = .ok (.Ok ())) :
    account.owner = program := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  by_contra different
  simp only [history.require_program_account, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey, eqRow,
    decide_eq_false different, Aeneas.Std.bind_tc_eq, bind_ok, Bool.not_false, ite_true] at h
  cases h

theorem checked_copy_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (copy : account_write.AccountCopyV1)
    (program : solana_pubkey.Pubkey) (size : Usize) (rent : solana_rent.Rent)
    (h : pair_forest.require_program_owned_zeroed_copy_v1 account copy program size rent = .ok (.Ok ())) :
    copy.copied_owner = program := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  by_contra different
  simp only [pair_forest.require_program_owned_zeroed_copy_v1,
    history.require_program_account_owner_v1, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey, eqRow,
    decide_eq_false different, Aeneas.Std.bind_tc_eq, bind_ok, Bool.not_false, ite_true,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  cases h

theorem zeroed_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey)
    (size : Usize) (rent : solana_rent.Rent)
    (h : pair_forest.require_program_owned_zeroed account program size rent = .ok (.Ok ())) :
    account.owner = program := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  by_contra different
  simp only [pair_forest.require_program_owned_zeroed, history.require_program_account,
    core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey,
    eqRow, decide_eq_false different, Aeneas.Std.bind_tc_eq, bind_ok, Bool.not_false, ite_true,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  cases h

/-- A fresh target's ORIGINAL metadata is Pool- or System-owned. The source
does not change AccountInfo.owner when the CPI returns a refreshed copy. -/
theorem fresh_input_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (program expected system : solana_pubkey.Pubkey)
    (size : Usize) (preparation : processor.FreshPdaPreparationV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : processor.plan_fresh_program_pda account program expected size = .ok (.Ok preparation)) :
    account.owner = program ∨ account.owner = system := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  by_cases hp : account.owner = program
  · exact Or.inl hp
  by_cases hs : account.owner = system
  · exact Or.inr hs
  exfalso
  unfold processor.plan_fresh_program_pda at h
  simp only [eqRow, systemId, decide_eq_false hp, decide_eq_false hs, bind_ok,
    Bool.false_eq_true, ite_false] at h
  accepted_steps h

/-- The checked subtraction, including its no-wrap proof, is reused from
write_range_checked; this result is width-generic. -/
theorem range_facts (len start stop : Usize) (bytes : Slice U8)
    (h : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true) :
    start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val := by
  simpa only [Slice.len, Usize.ofNatCore_val_eq] using
    write_range_checked len start stop (Slice.len bytes) h

/-- AS8C's source order is CHECKPOINT (192), then MASTER (384).
The checkpoint is a separate source type, not a root-history page. -/
theorem checkpoint_suffix {R : Type}
    (checkpoint master : solana_account_info.AccountInfo) (size : Usize)
    (ci : Array U8 192#usize) (mi : Array U8 384#usize)
    (initial out : List (Entry R))
    (h : checkpointWrites checkpoint master size ci mi initial = .ok (.Ok (),out)) :
    ∃ masterSize,
      pair_forest.account_data_len_v1 master = .ok (.Ok masterSize) ∧
      pair_forest.write_range_fits_v1 size 0#usize
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
        (Slice.len (Array.to_slice ci)) = .ok true ∧
      pair_forest.write_range_fits_v1 masterSize 0#usize
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
        (Slice.len (Array.to_slice mi)) = .ok true ∧
      account_write.write_account_data_v1 checkpoint 0#usize
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
        (Array.to_slice ci) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 master 0#usize
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
        (Array.to_slice mi) = .ok (.Ok ()) ∧
      out = initial ++ [
        .WRITE checkpoint 0#usize
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
          (Array.to_slice ci) (.Ok ()),
        .WRITE master 0#usize
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
          (Array.to_slice mi) (.Ok ())] := by
  unfold checkpointWrites write emit at h
  simp only [Aeneas.Std.lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals
    casesm* Unit
    have he := Result.ok_injective h
    cases he
    refine ⟨_,by assumption,by assumption,by assumption,by assumption,by assumption,?_⟩
    simp only [List.append_assoc]
    rfl

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @program_owner
#check @checked_copy_owner
#check @zeroed_owner
#check @fresh_input_owner
#check @range_facts
#check @checkpoint_suffix
#print axioms program_owner
#print axioms checked_copy_owner
#print axioms zeroed_owner
#print axioms fresh_input_owner
#print axioms range_facts
#print axioms checkpoint_suffix
end AspisRefine.Pool.VaultConfig.Write6
end
