import I3MaskPathReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem selector_mask_sum_polynomial
    (values : Array aspis_core.field.QM31 16#usize) (mask : U16) (out : aspis_core.field.QM31)
    (hv : ∀ q ∈ values.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, (p i).eval x=absQM31 values[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16 values mask=ok out) :
    CanonQM31 out ∧ absQM31 out=(maskSumPolynomial p mask).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16 at success
  obtain ⟨count,hcount,success⟩ := I1.bind_returns _ _ _ success
  have ecount := successfulValue_eq _ count hcount
  dsimp only [maskSumPolynomial]
  rw [ecount]
  by_cases hc : count>8#u32
  · simp only [hc,↓reduceIte,bind_ok] at success ⊢
    obtain ⟨co,eo⟩ := mask_path_readback values (~~~mask) true aspis_core.field.QM31.ONE out hv qm31_one_canon p x ep success
    refine ⟨co,?_⟩
    simpa only [Polynomial.eval_add,Polynomial.eval_one,absQM31_one] using eo
  · simp only [hc,↓reduceIte,bind_ok] at success ⊢
    obtain ⟨co,eo⟩ := mask_path_readback values mask false aspis_core.field.QM31.ZERO out hv qm31_zero_canon p x ep success
    exact ⟨co,by simpa only [absQM31_zero,zero_add] using eo⟩

#print axioms selector_mask_sum_polynomial
end I3
