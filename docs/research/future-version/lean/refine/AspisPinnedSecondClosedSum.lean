import R1QueryResidualBridge
import AspisFinalSumcheckModel

/-! Generic notation for the unchanged closed sum and its residual identity.
The arithmetic remains symbolic in both fields. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1
open scoped BigOperators
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [DecidableEq E]
  [Algebra (ZMod AspisCircleGroupOrder.P) E] [Algebra (ZMod AspisCircleGroupOrder.P) K]

/-- This is exactly the existing 64-column accumulated second check. -/
def secondClosedSum (iota : K →+* E) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho : K) : E :=
  ∑ j : Fin 64, d.f j * iota
    (∑ k : Fin 22, rho^k.val * QueryResidualBridge.basis q k j)

/-- All zero residuals imply the existing closed-sum equality at any rho. -/
theorem second_closed_sum_of_zero (iota : K →+* E) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho : K)
    (hz : QueryResidualBridge.residuals d q = fun _ => 0) :
    secondClosedSum iota d q rho =
      AspisFuture.StageD.rhs2Of iota rho (QueryResidualBridge.values d q) := by
  have hb : (∑ k : Fin 22, (iota rho)^k.val * QueryResidualBridge.residuals d q k) = 0 := by
    rw [hz]
    simp only [mul_zero,Finset.sum_const_zero]
  rw [QueryResidualBridge.residuals_eq iota d q,
    ResidualBatch.weighted_residual_identity] at hb
  exact (sub_eq_zero.mp hb).symm

#print axioms second_closed_sum_of_zero
end AspisRefine.PinnedArithmetic
