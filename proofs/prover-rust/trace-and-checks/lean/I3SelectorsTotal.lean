import I3SelectorsPolynomial
import I3ArrayDefault
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem selectors_polynomial_total (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hp : ∀ q ∈ point.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<10 → (p i).eval x=absQM31 point.val[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point point=ok out) :
    (∀ q ∈ out.high.val, CanonQM31 q) ∧ (∀ q ∈ out.low.val, CanonQM31 q) ∧
    (∀ j, absQM31 out.high[j]! =(selectorTree p 6 j).eval x) ∧
    (∀ j, absQM31 out.low[j]! =(selectorTree (fun k => p (6+k)) 4 j).eval x) := by
  obtain ⟨ch,cl,eh,el⟩ := selectors_polynomial platform point out hp p x ep success
  refine ⟨ch,cl,?_,?_⟩
  · intro j
    by_cases hj : j<64
    · exact eh ⟨j,hj⟩
    · rw [array_default_ge out.high j (by change 64≤j; omega),absQM31_default,
        selectorTree_eval,selectorTree_zero_outside (fun i => (p i).eval x) 6 j (by omega)]
  · intro j
    by_cases hj : j<16
    · exact el ⟨j,hj⟩
    · rw [array_default_ge out.low j (by change 16≤j; omega),absQM31_default,
        selectorTree_eval,selectorTree_zero_outside (fun i => (p (6+i)).eval x) 4 j (by omega)]

#print axioms selectors_polynomial_total
end I3
