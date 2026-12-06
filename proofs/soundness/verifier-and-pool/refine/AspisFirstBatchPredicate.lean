import AspisAcceptanceAlgebra

open scoped BigOperators
namespace AspisRefine

/-- The unchanged model's residual predicate from its two weighted sums.
Kept generic so concrete field instance reduction is never a proof method. -/
theorem first_batch_of_sums {K E : Type} [Field K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (iota : K →+* E) (rho : K) (d : AspisR1.MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144)
    (h : (∑ j : Fin 22, (iota rho)^j.val * AspisR1.FirstFold.foldWord d.alpha0
      (AspisR1.TwoFoldExtraction.batchedWord d.W d.gamma) (q j)) =
        ∑ j : Fin 22, (iota rho)^j.val * d.V (q j)) :
    AspisAcceptance.FirstBatch iota rho d q := by
  unfold AspisAcceptance.FirstBatch AspisPairResidual.firstResiduals
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

#print axioms first_batch_of_sums
end AspisRefine
