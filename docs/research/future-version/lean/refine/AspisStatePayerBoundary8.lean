import AspisStateFreshExclusion6
import AspisPoolNonTokenWrites
import AspisStateRuntime6

/-! Status: target not yet established.
RuntimeAtomic6 is a named UNADOPTED hypothesis, unused here.
These are local source obligations, not a successful-root counterexample.
EntryOwner8 is pending the soundness lead's round 34. -/
noncomputable section
namespace AspisRefine.State.Fold8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- Input serialization owner equals physical owner. Pending the soundness
lead's round 34; exactly the indexed round-7 ownerRead equation. -/
def EntryOwner8 (accounts : Slice solana_account_info.AccountInfo)
    (state : PhysicalAccountState) : Prop :=
  ∀ i account, Slice.index_usize accounts i = .ok account →
    account.owner = (state account.key).copied_owner

/-- A nonzero, decoded, full-sized marker image. Occupied alone is NOT a
marker type: it also includes master and lane accounts. -/
def ExistingMarker8 (program : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) : Prop :=
  Occupied program state key ∧
  (state key).copied_data.deref.val.length = 208 ∧
  ∃ payload, aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker
    (state key).copied_data.deref = .ok (.Ok payload)

theorem fresh_target_excludes_marker8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : EntryOwner8 accounts state)
    (index : Usize) (account : solana_account_info.AccountInfo)
    (passed : Slice.index_usize accounts index = .ok account)
    (expected : solana_pubkey.Pubkey) (bytes : Usize)
    (preparation : processor.FreshPdaPreparationV1)
    (accepted : processor.plan_fresh_program_pda account program expected bytes =
      .ok (.Ok preparation)) :
    ¬ ExistingMarker8 program state account.key := by
  intro marker
  exact Runtime6.fresh_plan_excludes_occupied eqRow state borrow program account
    (entryOwner index account passed) expected bytes preparation accepted marker.1

/-- Source payer check: the exact remaining owner condition. This does not
assert that program = System is a valid deployed Pool occurrence. -/
theorem payer_marker_owner8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : EntryOwner8 accounts state)
    (index : Usize) (payer system : solana_account_info.AccountInfo)
    (passed : Slice.index_usize accounts index = .ok payer)
    (marker : ExistingMarker8 program state payer.key)
    (accepted : processor.require_payer_and_system_program payer system = .ok (.Ok ())) :
    solana_sdk_ids.system_program.id = .ok program := by
  have owner : payer.owner = program := (entryOwner index payer passed).trans marker.1.1
  unfold processor.require_payer_and_system_program at accepted
  accepted_steps accepted
  all_goals
    simp_all only [Bool.not_eq_true,core.cmp.impls.PartialEqShared.ne]
    have same := key_eq_of_ne_false eqRow program _ (by assumption)
    rw [same]

/-- A token parse from an actual borrowed account cannot be a 208-byte marker.
No writable-set or address-disjointness assertion is a premise. -/
theorem borrowed_token_excludes_marker8
    (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8) (token : vault.LegacyTokenAccountV1)
    (read : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release))
    (deref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes)
    (parsed : vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token)) :
    ¬ ExistingMarker8 program state account.key := by
  have hb := borrow account guard release bytes read deref
  have hl := token_parse_length bytes token parsed
  intro marker
  rw [hb,marker.2.1] at hl
  omega

set_option pp.fullNames true
set_option pp.piBinderNames true
#print EntryOwner8
#print ExistingMarker8
#check @fresh_target_excludes_marker8
#check @payer_marker_owner8
#check @borrowed_token_excludes_marker8
#print axioms fresh_target_excludes_marker8
#print axioms payer_marker_owner8
#print axioms borrowed_token_excludes_marker8
end AspisRefine.State.Fold8
end
