import AspisStateTokenExtraction9
import AspisStateSystemFunding11

/-! Status: target not yet established.
AS8I vault exclusion from the emitted planner, including both branches.
EntryOwner is ADOPTED (P1-ACC round 34; OWNER-DECISIONS-20261118 item 3).
The ownerRead below is its single-account projection at the root entry.
This does not yet connect every InitializeAccount3 occurrence to that planner. -/
noncomputable section
namespace AspisRefine.State.Initialize11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- The existing-vault validator really borrows and parses this account. -/
theorem initialized_empty_reads_token11
    (program pool mint : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (accepted : processor.require_initialized_empty_vault program pool mint account = .ok (.Ok ())) :
    Fold9.ReadToken9 account := by
  unfold processor.require_initialized_empty_vault at accepted
  accepted_steps accepted
  all_goals exact ⟨_,_,_,_,by assumption,by assumption,
    Fold9.parsed_token_branch9 _ _ _ (by assumption) (by assumption)⟩

private theorem read_unit_branch11
    (f : Result (core.result.Result Unit solana_program_error.ProgramError))
    (r : core.result.Result Unit solana_program_error.ProgramError) (u : Unit)
    (read : f = .ok r)
    (branch : core.result.Result.Insts.CoreOpsTry.branch r =
      .ok (core.ops.control_flow.ControlFlow.Continue u)) : f = .ok (.Ok ()) := by
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
  | Ok v => cases v; exact read

/-- The AS8I vault planner never accepts an old marker at its vault position.
Existing Token accounts are excluded by 165 versus 208 bytes; the creation
branch is excluded by its actual System-owner check. No PDA/key assumption. -/
theorem vault_plan_excludes_marker11
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program pool mint system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (programDistinct : program ≠ system)
    (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (before account.key).copied_owner)
    (preparation : processor.VaultPreparationV1)
    (accepted : processor.plan_vault_initialization program pool mint account = .ok (.Ok preparation)) :
    ¬ Fold8.ExistingMarker8 program before account.key := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  intro marker
  have owner : account.owner = program := ownerRead.trans marker.1.1
  unfold processor.plan_vault_initialization at accepted
  have different : decide (program = system) = false := decide_eq_false_iff_not.mpr programDistinct
  simp only [systemId,eqRow,owner,different,bind_ok,Bool.false_eq_true,ite_false] at accepted
  accepted_steps accepted
  all_goals
    have normalized : processor.require_initialized_empty_vault program pool mint account = .ok (.Ok ()) := by
      apply read_unit_branch11 <;> first | assumption | exact ()
    exact Fold9.read_token_not_marker9 before borrow program account
      (initialized_empty_reads_token11 program pool mint account normalized) marker

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialized_empty_reads_token11
#check @vault_plan_excludes_marker11
#print axioms initialized_empty_reads_token11
#print axioms vault_plan_excludes_marker11
end AspisRefine.State.Initialize11
end
