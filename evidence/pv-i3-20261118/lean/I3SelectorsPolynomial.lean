import I3SelectorsReadback
import I3SelectorDegree
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem selectors_polynomial (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hp : ∀ q ∈ point.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<10 → (p i).eval x=absQM31 point.val[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point point=ok out) :
    (∀ q ∈ out.high.val, CanonQM31 q) ∧ (∀ q ∈ out.low.val, CanonQM31 q) ∧
    (∀ j : Fin 64, absQM31 out.high[j.val]! =(selectorTree p 6 j.val).eval x) ∧
    (∀ j : Fin 16, absQM31 out.low[j.val]! =(selectorTree (fun k => p (6+k)) 4 j.val).eval x) := by
  obtain ⟨ch,cl,eh,el⟩ := selectors_readback platform point out hp success
  refine ⟨ch,cl,?_,?_⟩
  · intro j
    rw [eh j,selectorTree_eval]
    exact selectorTree_congr _ _ 6 j.val (by intro i hi; exact (ep i (by omega)).symm)
  · intro j
    rw [el j,selectorTree_eval]
    exact selectorTree_congr _ _ 4 j.val (by intro i hi; exact (ep (6+i) (by omega)).symm)

#print axioms selectors_polynomial
end I3
