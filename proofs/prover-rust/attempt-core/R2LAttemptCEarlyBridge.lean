import R2LAttemptCEarlyModelRows

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Complete early16 emitted result at the code-determined issued record.
Only target width and canonical inputs remain; native returningness, raw
cells, model points, inactive balancing and rank transport are all derived.
The unused payload fields are arbitrary and do not affect this guard. -/
theorem B_early16_result {Ch : Type} (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) :
    prover.trace_guard_early16 alpha=ok (decide
      (PTOP.GuardModel.early16 (issuedEarlyRecord payload alpha))) := by
  obtain ⟨w,raw,hw,hp,he,build,canonical,decoded,result⟩ :=
    early16_decoded_buffer hAny hPair platform alpha ca
  have readback : ∀ (r : Usize) (hr : r.val < 1024),
      guardPrivateVector raw 16#usize r = fun k =>
        PTOP.GuardModel.balancedRaw (issuedEarlyRecord payload alpha) 1023
          ⟨r.val,hr⟩ (Fin.castLE (by decide) k) := by
    intro r hr
    funext k
    rw [decoded r hr k]
    dsimp only
    rw [PTOP.GuardModel.balancedRaw]
    simp only [ite_apply,Pi.sub_apply]
    rw [propext (issued_early_inactive payload alpha r hr)]
    rw [early_model_cells platform payload alpha ca w hp he ⟨r.val,hr⟩ k,
      early_model_cells platform payload alpha ca w hp he 1023 k]
    rfl
  have model := guard_covered_model_decision hAny hPair platform (issuedEarlyRecord payload alpha)
    raw 16#usize (by decide) canonical readback
  rw [result]
  exact (guard_covered_rank_decision hAny hPair platform raw 16#usize (by decide) canonical).symm.trans model

/-- Named bridge in the completeness model's exact early16 vocabulary. -/
theorem B_early16 {Ch : Type} (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) :
    prover.trace_guard_early16 alpha=ok true ↔
      PTOP.GuardModel.early16 (issuedEarlyRecord payload alpha) := by
  rw [B_early16_result hAny hPair platform payload alpha ca]
  simp only [Result.ok.injEq,decide_eq_true_eq]

theorem B_early16_false {Ch : Type} (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) :
    prover.trace_guard_early16 alpha=ok false ↔
      ¬ PTOP.GuardModel.early16 (issuedEarlyRecord payload alpha) := by
  rw [B_early16_result hAny hPair platform payload alpha ca]
  simp only [Result.ok.injEq,decide_eq_false_iff_not]

#print axioms B_early16_result
#print axioms B_early16
#print axioms B_early16_false
end PTOP.R2L.C
end
