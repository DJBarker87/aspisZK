import R2LEffectsHistory

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

/-- An exact no-reservation or one-reservation transition at the supplied public
statement digest and caller nonce. -/
def LedgerReservationAt {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial final : LedgerModelState F Err Kind) (digest nonce : Array U8 32#usize) : Prop :=
  final = initial ∨ ∃ reserved, LedgerModelStep fs initial digest nonce reserved final

/-- All context guards are retained. A returning reserve/build has zero or one
record; material errors after reservation retain that record and partial state. -/
theorem forest_reservation_at {F File Err Kind H : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (secret : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (initial : LedgerModelState F Err Kind) :
    EffectReturns (fun pair => LedgerReservationAt fs initial pair.2 context.statement_digest context.mask_nonce)
      (StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
        digest (ledgerModelStore fs) secret hash binding context initial) := by
  unfold StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
  apply effect_returns_bind_all
  intro guard
  cases guard <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  · split
    · exact effect_returns_ok _ _ (Or.inl rfl)
    · split
      · exact effect_returns_ok _ _ (Or.inl rfl)
      · apply effect_returns_bind
        rintro ⟨reserved,next⟩ returned
        have progress : LedgerReservationAt fs initial next context.statement_digest context.mask_nonce :=
          Or.inr ⟨reserved,(ledger_model_return_iff fs initial context.statement_digest context.mask_nonce reserved next).mp returned⟩
        simp only [Aeneas.Std.uncurry]
        repeat' (first
          | (with_reducible apply effect_returns_ok; exact progress)
          | (with_reducible apply effect_returns_bind_all; intro x)
          | (simp only [Aeneas.Std.uncurry,bind_ok,bind_tc_eq])
          | split)
  · exact effect_returns_ok _ _ (Or.inl rfl)


private theorem effect_returns_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c]
    {a b : Result α} (ha : EffectReturns P a) (hb : EffectReturns P b) :
    EffectReturns P (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- Every returning attempt contains at most one complete reservation step.
The source's arithmetic and guard outcomes are arbitrary and left unchanged. -/
theorem attempt_reservation_at {F File Err Kind H C : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant)
    (secret : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (initial : LedgerModelState F Err Kind) (check : C) :
    EffectReturns (fun triple => LedgerReservationAt fs initial triple.2.1 context.statement_digest context.mask_nonce)
      (prover.prove_masked_with_attempt digest checkInst (ledgerModelStore fs)
        pub compiled variant hash context binding secret initial check) := by
  unfold prover.prove_masked_with_attempt
  apply effect_returns_bind
  rintro ⟨out,final⟩ returned
  have progress := forest_reservation_at fs digest secret hash binding context initial (out,final) returned
  simp only [Aeneas.Std.uncurry]
  repeat' (first
    | (with_reducible apply effect_returns_ok; exact progress)
    | (with_reducible apply effect_returns_bind_all; intro x)
    | (with_reducible apply effect_returns_ite)
    | (simp only [Aeneas.Std.uncurry,bind_ok,bind_tc_eq])
    | split)


end PTOP.R2L
end
