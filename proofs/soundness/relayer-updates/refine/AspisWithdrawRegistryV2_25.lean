import AspisWithdrawRegistry24

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix25
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24
attribute [local instance] Classical.propDecidable

abbrev EntryValueV2_25 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2

theorem from_entry_program25 (pool : solana_pubkey.Pubkey) (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (entry : EntryValueV2_25) (generation : U64)
    (loader : solana_pubkey.Pubkey) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (success : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot =
      .ok (.Ok authenticated)) :
    entry.verifier_program = selection.verifier_program := by
  unfold registry.verifier_selection_from_entry_v2 at success
  accepted_steps24 success
  all_goals
    apply array_ne_false24
    first
    | assumption
    | (rw [‹core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 _ _ = Result.ok _›]
       congr 1; simpa using ‹¬ _ = true›)

#print axioms from_entry_program25
theorem decode_of_result_ok25 (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    {T E : Type} {source : Result (core.result.Result T E)} {r : core.result.Result T E} {value : T}
    (decoded : source = .ok r) (ok : core.result.Result.ok r = .ok (some value)) :
    source = .ok (.Ok value) := by
  rw [resultOk T E r] at ok
  cases r with
  | Ok x =>
    have same := Option.some.inj (Result.ok_injective ok)
    subst same
    exact decoded
  | Err e => cases Result.ok_injective ok

theorem authenticate_v2_entry25
    (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (success : registry.authenticate_verifier_selection_v2 pool policy (Registry18 a) selection slot = .ok (.Ok authenticated)) :
    ∃ (entry : EntryValueV2_25) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = selection.verifier_program := by
  have registryLength : Slice.len (Registry18 a) = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Registry18,Slice.len_val]
  have registry0 : Slice.index_usize (Registry18 a) 0#usize = .ok (a 7) := by simp [Registry18,Slice.index_usize]
  have registry1 : Slice.index_usize (Registry18 a) 1#usize = .ok (a 8) := by simp [Registry18,Slice.index_usize]
  unfold registry.authenticate_verifier_selection_v2 at success
  simp only [registryLength,registry0,registry1,lift,bind_ok,
    show (2#usize != 2#usize) = false from rfl, Bool.false_eq_true,ite_false] at success
  accepted_steps24 success
  all_goals
    refine Exists.intro ?_ (Exists.intro ?_ (Exists.intro ?_ (Exists.intro ?_ ⟨?_,?_,?_,?_⟩)))
    rotate_left 4
    · assumption
    · assumption
    · apply decode_of_result_ok25 resultOk <;> assumption
    · exact from_entry_program25 _ _ _ _ _ _ _ _ (by assumption)

end AspisRefine.BorrowFix25
end
