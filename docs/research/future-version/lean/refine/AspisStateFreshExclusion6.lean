import AspisStateMarkerAdmission

/-! Status: target not yet established. Source-side exclusion of existing
Pool-owned nonzero accounts from the common fresh-PDA planner. This is not
an assumed footprint, a marker-size result or whole-root preservation. -/
noncomputable section
namespace AspisRefine.State.Runtime6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- AS8I/AS8C/AS8D creation planning cannot accept an existing Pool-owned
nonzero account. Reuses the unchanged broad Occupied predicate ONLY for this
fresh-account exclusion; Occupied is not a marker-type definition. -/
theorem fresh_plan_excludes_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (state account.key).copied_owner)
    (expected : solana_pubkey.Pubkey) (bytes : Usize)
    (preparation : processor.FreshPdaPreparationV1)
    (accepted : processor.plan_fresh_program_pda account program expected bytes =
      .ok (.Ok preparation)) :
    ¬ Occupied program state account.key := by
  rintro ⟨owned,nonzero⟩
  have owner : account.owner = program := ownerRead.trans owned
  unfold processor.plan_fresh_program_pda at accepted
  rw [eqRow account.owner program] at accepted
  simp only [owner,decide_true] at accepted
  accepted_steps accepted
  all_goals
    first
    | (exfalso; solve | simp_all only [Result.ok.injEq,Bool.true_eq_false])
    | (have bytes := borrowRow account _ _ _ (by assumption) (by assumption)
       dsimp only at bytes
       simp_all only [Result.ok.injEq,Bool.false_eq_true])

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @fresh_plan_excludes_occupied
#print axioms fresh_plan_excludes_occupied
end AspisRefine.State.Runtime6
end
