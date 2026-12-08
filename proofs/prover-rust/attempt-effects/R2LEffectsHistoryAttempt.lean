import R2LEffectsHistoryReserve

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

private theorem effect_returns_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c]
    {a b : Result α} (ha : EffectReturns P a) (hb : EffectReturns P b) :
    EffectReturns P (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- Every returning attempt contains at most one complete reservation step.
The source's arithmetic and guard outcomes are arbitrary and left unchanged. -/
theorem attempt_history_progress {F File Err Kind H C : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant)
    (secret : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (initial : LedgerModelState F Err Kind) (check : C) :
    EffectReturns (fun triple => LedgerProgress fs initial triple.2.1 1)
      (prover.prove_masked_with_attempt digest checkInst (ledgerModelStore fs)
        pub compiled variant hash context binding secret initial check) := by
  unfold prover.prove_masked_with_attempt
  apply effect_returns_bind
  rintro ⟨out,final⟩ returned
  have progress := forest_history_progress fs digest secret hash binding context initial (out,final) returned
  simp only [Aeneas.Std.uncurry]
  repeat' (first
    | (with_reducible apply effect_returns_ok; exact progress)
    | (with_reducible apply effect_returns_bind_all; intro x)
    | (with_reducible apply effect_returns_ite)
    | (simp only [Aeneas.Std.uncurry,bind_ok,bind_tc_eq])
    | split)

end PTOP.R2L
end
